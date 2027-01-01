use super::Declarations;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId, NameId, Signature, Theorem};
use std::collections::{HashMap, hash_map::Entry};

mod projection;
#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub(super) const DOMAIN: CheckError = Unsupported("product as a binder domain");
const LIMIT: CheckError = Unsupported("scoped product limit");
const CONVERSION: CheckError = Unsupported("product requires conversion");
const DEPTH: usize = 128;

type Id = usize;
type Checked<T> = Result<T, CheckError>;

#[derive(Eq, Hash, PartialEq)]
enum DomainPart {
    Sort(usize),
    Constant(NameId, usize),
    Identity(NameId, usize),
    Expression(u32),
}

#[derive(Default)]
struct ClosedDomains {
    last: Option<(ExprId, (Id, usize))>,
    last_sort: Option<(LevelId, Id)>,
    sorts: HashMap<usize, (Id, usize)>,
    judgments: HashMap<(DomainPart, Option<DomainPart>), (Id, usize)>,
    identities: HashMap<NameId, Vec<usize>>,
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
    Sort(usize),
    Alias(usize),
    Const(u32, usize),
    Definition(u32, usize),
    Var(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Let(Id, Id, Id),
    Proj(NameId, usize, Id),
}

impl Node {
    fn loose(self, bound: impl Fn(Id) -> usize) -> usize {
        match self {
            Self::Var(index) => index.saturating_add(1),
            Self::Pi(domain, body) | Self::Lam(domain, body) => {
                bound(domain).max(bound(body).saturating_sub(1))
            }
            Self::App(function, argument) => bound(function).max(bound(argument)),
            Self::Let(ty, value, body) => bound(ty)
                .max(bound(value))
                .max(bound(body).saturating_sub(1)),
            Self::Proj(_, _, receiver) => bound(receiver),
            Self::Sort(_) | Self::Alias(_) | Self::Const(..) | Self::Definition(..) => 0,
        }
    }

    fn universe(self) -> Checked<usize> {
        match self {
            Self::Sort(level) => Ok(level),
            Self::App(..)
            | Self::Definition(..)
            | Self::Alias(_)
            | Self::Proj(..)
            | Self::Let(..) => Err(CONVERSION),
            _ => Err(Invalid("expected a type")),
        }
    }

    fn product_sort(
        self,
        domains: &[usize],
        imax: impl FnOnce(&[usize], usize) -> Checked<usize>,
    ) -> Checked<Node> {
        Ok(Self::Sort(imax(domains, self.universe()?)?))
    }

    fn bind_domain(self, domain: Id, context: &mut Vec<Id>) -> Checked<usize> {
        let level = self.universe()?;
        context.push(domain);
        Ok(level)
    }

    fn application(
        self,
        argument: Id,
        actual: Id,
        compare: impl FnOnce(Id, Id) -> Checked<()>,
    ) -> Checked<(Id, Edit)> {
        match self {
            Self::Pi(domain, body) => {
                if domain != actual {
                    compare(actual, domain)?;
                }
                Ok((body, Edit::Substitute(argument)))
            }
            Self::App(..) | Self::Definition(..) | Self::Proj(..) | Self::Let(..) => {
                Err(CONVERSION)
            }
            _ => Err(Invalid("expected a function")),
        }
    }

    fn map_children(
        self,
        depth: usize,
        mut visit: impl FnMut(Id, usize) -> Checked<Id>,
    ) -> Checked<Self> {
        Ok(match self {
            Self::Pi(domain, body) => Self::Pi(visit(domain, depth)?, visit(body, depth + 1)?),
            Self::Lam(domain, body) => Self::Lam(visit(domain, depth)?, visit(body, depth + 1)?),
            Self::App(function, argument) => {
                Self::App(visit(function, depth)?, visit(argument, depth)?)
            }
            Self::Let(ty, value, body) => Self::Let(
                visit(ty, depth)?,
                visit(value, depth)?,
                visit(body, depth + 1)?,
            ),
            Self::Proj(owner, index, receiver) => Self::Proj(owner, index, visit(receiver, depth)?),
            Self::Sort(_)
            | Self::Alias(_)
            | Self::Var(_)
            | Self::Const(..)
            | Self::Definition(..) => self,
        })
    }
}

pub(crate) fn binding<T: Copy>(context: &[T], index: usize) -> Checked<(T, usize)> {
    const UNBOUND: CheckError = Invalid("unbound variable");
    let shift = index.checked_add(1).ok_or(UNBOUND)?;
    let position = context.len().checked_sub(shift).ok_or(UNBOUND)?;
    Ok((context[position], shift))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Edit {
    Lift(usize),
    Substitute(Id),
}

impl Edit {
    fn variable(
        self,
        index: usize,
        depth: usize,
        replace: impl FnOnce(Id, usize) -> Checked<Node>,
    ) -> Checked<Node> {
        if index < depth {
            return Ok(Node::Var(index));
        }
        match self {
            Self::Lift(shift) => Ok(Node::Var(index.checked_add(shift).ok_or(LIMIT)?)),
            Self::Substitute(argument) if index == depth => replace(argument, depth),
            Self::Substitute(_) => Ok(Node::Var(index - 1)),
        }
    }
}

pub(crate) struct Checker<'a> {
    pub(crate) families: Option<&'a Declarations>,
    pub(crate) scope: Scope<'a>,
    context: Vec<Id>,
    lets: HashMap<usize, Id>,
    projections: Vec<ExprId>,
    constants: HashMap<(NameId, usize), (Id, Id)>,
    declared_types: HashMap<NameId, DeclaredType>,
    store: Store<'a>,
}

struct DeclaredType {
    slots: Vec<usize>,
    types: HashMap<Vec<usize>, Id>,
}

impl DeclaredType {
    fn instantiate(
        entry: Entry<'_, NameId, Self>,
        scope: &mut Scope,
        params: &[NameId],
        levels: &[LevelId],
        lower: impl FnOnce(&mut Scope) -> Checked<Id>,
    ) -> Checked<Id> {
        let key = |scope: &mut Scope, slots: &[usize]| {
            slots
                .iter()
                .map(|&slot| scope.sort(levels[slot]))
                .collect::<Checked<Vec<_>>>()
        };
        let cache = match entry {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let (ty, slots) = scope.with_arguments(params, levels, |scope| {
                    let ty = lower(scope)?;
                    Ok((ty, scope.visited_parameter_slots(params)))
                })?;
                let types = HashMap::from([(key(scope, &slots)?, ty)]);
                entry.insert(Self { slots, types });
                return Ok(ty);
            }
        };
        match cache.types.entry(key(scope, &cache.slots)?) {
            Entry::Occupied(entry) => Ok(*entry.get()),
            Entry::Vacant(entry) => {
                let (params, arguments): (Vec<_>, Vec<_>) = cache
                    .slots
                    .iter()
                    .map(|&slot| (params[slot], levels[slot]))
                    .unzip();
                Ok(*entry.insert(scope.with_arguments(&params, &arguments, lower)?))
            }
        }
    }
}

struct Store<'a> {
    arena: &'a Arena,
    declarations: &'a Declarations,
    nodes: Vec<Node>,
    loose: Vec<usize>,
    rigid: Vec<bool>,
    ids: HashMap<Node, Id>,
    instances: HashMap<Vec<usize>, usize>,
    levels: Vec<Vec<usize>>,
    lowered: HashMap<(NameId, usize, u32), Id>,
    aliases: HashMap<NameId, SortAlias>,
    deferred: Vec<DeferredSort>,
    remaining: usize,
}

struct SortAlias {
    slots: Vec<usize>,
    params: Vec<NameId>,
    sorts: HashMap<Vec<usize>, usize>,
}

struct DeferredSort {
    name: NameId,
    level: LevelId,
    arguments: Vec<usize>,
    result: Option<usize>,
}

impl Store<'_> {
    fn intern(&mut self, node: Node) -> Id {
        *self.ids.entry(node).or_insert_with(|| {
            let id = self.nodes.len();
            self.loose.push(node.loose(|child| self.loose[child]));
            self.rigid.push(match node {
                Node::Sort(_) | Node::Var(_) => true,
                Node::Pi(domain, body) => self.rigid[domain] && self.rigid[body],
                _ => false,
            });
            self.nodes.push(node);
            id
        })
    }

    fn visit(&mut self) -> Checked<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        Ok(())
    }

    fn step(&mut self, fuel: usize) -> Checked<usize> {
        self.visit()?;
        fuel.checked_sub(1).ok_or(LIMIT)
    }

    fn spine(&mut self, mut function: ExprId, argument: ExprId) -> Checked<(ExprId, Vec<ExprId>)> {
        let mut arguments = vec![argument];
        while let Expr::App {
            function: head,
            argument,
        } = *self.arena.get(function)
        {
            self.visit()?;
            arguments.push(argument);
            function = head;
        }
        Ok((function, arguments))
    }

    fn instance(&mut self, scope: &mut Scope, levels: &[LevelId]) -> Checked<usize> {
        if levels.is_empty() {
            return Ok(0);
        }
        let args = levels
            .iter()
            .map(|&level| scope.sort(level))
            .collect::<Checked<Vec<_>>>()?;
        Ok(*self.instances.entry(args).or_insert_with_key(|args| {
            self.levels.push(args.clone());
            self.levels.len() - 1
        }))
    }

    fn constant(
        &mut self,
        scope: &mut Scope,
        name: NameId,
        levels: &[LevelId],
        instance: usize,
    ) -> Checked<Node> {
        let declaration = self.declarations.get(&name);
        if let Some(decl) = declaration
            && let Some(body) = decl.body
            && let Expr::Sort(level) = *self.arena.get(body)
        {
            if levels.len() != decl.params.len() {
                return Err(Invalid("universe arity mismatch"));
            }
            let alias = match self.aliases.entry(name) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let slots = scope.parameter_slots(level, &decl.params)?;
                    entry.insert(SortAlias {
                        params: slots.iter().map(|&slot| decl.params[slot]).collect(),
                        slots,
                        sorts: HashMap::new(),
                    })
                }
            };
            let arguments = alias
                .slots
                .iter()
                .map(|&slot| scope.sort(levels[slot]))
                .collect::<Checked<Vec<_>>>()?;
            let id = alias
                .sorts
                .entry(arguments)
                .or_insert_with_key(|arguments| {
                    let id = self.deferred.len();
                    self.deferred.push(DeferredSort {
                        name,
                        level,
                        arguments: arguments.clone(),
                        result: None,
                    });
                    id
                });
            return Ok(Node::Alias(*id));
        }
        Ok(if declaration.is_some_and(|decl| decl.body.is_some()) {
            Node::Definition(name.0, instance)
        } else {
            Node::Const(name.0, instance)
        })
    }

    fn is_identity(&self, function: Id) -> bool {
        let Node::Definition(name, _) = self.nodes[function] else {
            return false;
        };
        self.declarations
            .get(&NameId(name))
            .and_then(|decl| decl.sort_identity_domain(self.arena))
            .is_some()
    }

    fn application(&self, function: Id, argument: Id) -> Node {
        if self.is_identity(function) {
            return self.nodes[argument];
        }
        Node::App(function, argument)
    }

    fn lower(
        &mut self,
        scope: &mut Scope,
        expr: ExprId,
        fuel: usize,
        mut memo: Option<&mut HashMap<u32, Id>>,
    ) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        if let Some(&id) = memo.as_ref().and_then(|cache| cache.get(&expr.index())) {
            return Ok(id);
        }
        let mut lower =
            |store: &mut Self, child| store.lower(scope, child, fuel, memo.as_deref_mut());
        let node = match *self.arena.get(expr) {
            Expr::Sort(level) => Node::Sort(scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Const { name, ref levels } => {
                let instance = self.instance(scope, levels)?;
                scope.charge_arguments(levels)?;
                self.constant(scope, name, levels, instance)?
            }
            Expr::Pi { domain, mut body } => {
                let mut domains = vec![lower(self, domain)?];
                while let Expr::Pi { domain, body: rest } = *self.arena.get(body) {
                    self.visit()?;
                    domains.push(lower(self, domain)?);
                    body = rest;
                }
                let mut result = lower(self, body)?;
                for domain in domains.into_iter().rev() {
                    result = self.intern(Node::Pi(domain, result));
                }
                self.nodes[result]
            }
            Expr::Lam { domain, body } => {
                let domain = lower(self, domain)?;
                let body = lower(self, body)?;
                Node::Lam(domain, body)
            }
            Expr::App { function, argument } => {
                let (head, arguments) = self.spine(function, argument)?;
                let mut function = lower(self, head)?;
                for argument in arguments.into_iter().rev() {
                    let argument = lower(self, argument)?;
                    function = self.intern(self.application(function, argument));
                }
                self.nodes[function]
            }
            Expr::Let { ty, value, body } => {
                Node::Let(lower(self, ty)?, lower(self, value)?, lower(self, body)?)
            }
            Expr::Proj {
                owner,
                index,
                receiver,
            } => Node::Proj(owner, index, lower(self, receiver)?),
        };
        let id = self.intern(node);
        if let Some(cache) = memo {
            cache.insert(expr.index(), id);
        }
        Ok(id)
    }

    fn instantiate_signature(
        &mut self,
        scope: &mut Scope,
        signature: &Signature,
        expr: ExprId,
        levels: usize,
    ) -> Checked<Id> {
        let caller = scope.enter_sorts(&signature.params, &self.levels[levels])?;
        let key = (signature.name, levels, expr.index());
        let result = if let Some(&id) = self.lowered.get(&key) {
            self.visit().map(|()| id)
        } else {
            self.lower(scope, expr, DEPTH, Some(&mut HashMap::new()))
                .inspect(|&id| {
                    self.lowered.insert(key, id);
                })
        };
        scope.restore(caller);
        result
    }

    fn rewrite(&mut self, root: Id, edit: Edit) -> Checked<Id> {
        if self.loose[root] == 0 {
            self.visit()?;
            return Ok(root);
        }
        enum Frame {
            Visit(Id, usize),
            Rebuild(Node),
        }
        let mut pending = vec![Frame::Visit(root, 0)];
        let mut results = Vec::new();
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Visit(id, depth) => {
                    self.visit()?;
                    if self.loose[id] <= depth {
                        results.push(id);
                    } else if let Node::Var(index) = self.nodes[id] {
                        let node = edit.variable(index, depth, |argument, shift| {
                            let lifted = self.rewrite(argument, Edit::Lift(shift))?;
                            Ok(self.nodes[lifted])
                        })?;
                        results.push(self.intern(node));
                    } else {
                        let node = self.nodes[id];
                        pending.push(Frame::Rebuild(node));
                        node.map_children(depth, |child, cutoff| {
                            pending.push(Frame::Visit(child, cutoff));
                            Ok(child)
                        })?;
                    }
                }
                Frame::Rebuild(node) => {
                    let node = node.map_children(0, |_, _| results.pop().ok_or(LIMIT))?;
                    results.push(self.intern(node));
                }
            }
        }
        results.pop().ok_or(LIMIT)
    }

    fn whnf(&mut self, scope: &mut Scope, mut id: Id) -> Checked<Id> {
        let mut fuel = DEPTH;
        loop {
            id = match self.nodes[id] {
                Node::Definition(name, levels) => {
                    let Some(signature) = self.declarations.get(&NameId(name)) else {
                        return Ok(id);
                    };
                    let Some(body) = signature.body else {
                        return Ok(id);
                    };
                    fuel = self.step(fuel)?;
                    self.instantiate_signature(scope, signature, body, levels)?
                }
                Node::Let(_, value, body) => {
                    fuel = self.step(fuel)?;
                    self.rewrite(body, Edit::Substitute(value))?
                }
                Node::App(function, argument) if self.is_identity(function) => {
                    fuel = self.step(fuel)?;
                    argument
                }
                _ => return Ok(id),
            };
        }
    }

    fn expose(&mut self, scope: &mut Scope, id: Id) -> Checked<Node> {
        let id = self.whnf(scope, id)?;
        let Node::Alias(index) = self.nodes[id] else {
            return Ok(self.nodes[id]);
        };
        let deferred = &mut self.deferred[index];
        if let Some(sort) = deferred.result {
            return Ok(Node::Sort(sort));
        }
        let params = &self.aliases[&deferred.name].params;
        let sort = scope.instantiate_sort(params, &deferred.arguments, deferred.level)?;
        deferred.result = Some(sort);
        Ok(Node::Sort(sort))
    }

    fn compare(&mut self, scope: &mut Scope, actual: Id, expected: Id) -> Checked<()> {
        if actual == expected {
            return Ok(());
        }
        let mut pending = vec![(actual, expected, false)];
        while let Some((actual, expected, in_app)) = pending.pop() {
            if actual == expected {
                continue;
            }
            let actual = self.whnf(scope, actual)?;
            let expected = self.whnf(scope, expected)?;
            if actual == expected {
                continue;
            }
            if !in_app && self.rigid[actual] && self.rigid[expected] {
                return Err(Invalid("product type mismatch"));
            }
            match (self.nodes[actual], self.nodes[expected]) {
                (Node::Alias(_) | Node::Sort(_), Node::Alias(_) | Node::Sort(_))
                    if self.expose(scope, actual)? == self.expose(scope, expected)? => {}
                (Node::App(left, argument), Node::App(right, other)) => {
                    self.visit()?;
                    pending.push((argument, other, true));
                    pending.push((left, right, true));
                }
                (Node::App(..) | Node::Definition(..) | Node::Proj(..), _)
                | (_, Node::App(..) | Node::Definition(..) | Node::Proj(..)) => {
                    return Err(CONVERSION);
                }
                (Node::Pi(left, body), Node::Pi(right, other))
                | (Node::Lam(left, body), Node::Lam(right, other)) => {
                    self.visit()?;
                    pending.push((body, other, in_app));
                    pending.push((left, right, in_app));
                }
                _ if in_app => return Err(CONVERSION),
                _ => return Err(Invalid("product type mismatch")),
            }
        }
        Ok(())
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn new(
        arena: &'a Arena,
        declarations: &'a Declarations,
        params: &[NameId],
    ) -> Checked<Self> {
        Ok(Self {
            families: None,
            scope: Scope::new(&arena.levels, params)?,
            context: Vec::new(),
            lets: HashMap::new(),
            projections: Vec::new(),
            constants: HashMap::new(),
            declared_types: HashMap::new(),
            store: Store {
                arena,
                declarations,
                nodes: Vec::new(),
                loose: Vec::new(),
                rigid: Vec::new(),
                ids: HashMap::new(),
                instances: HashMap::new(),
                levels: vec![Vec::new()],
                lowered: HashMap::new(),
                aliases: HashMap::new(),
                deferred: Vec::new(),
                remaining: 100_000,
            },
        })
    }

    fn infer_type(&mut self, domain: ExprId, fuel: usize) -> Checked<(Id, usize)> {
        let (term, ty) = self.infer(domain, fuel)?;
        Ok((term, self.store.expose(&mut self.scope, ty)?.universe()?))
    }

    fn domain_part(&mut self, expr: ExprId) -> Checked<DomainPart> {
        Ok(match *self.store.arena.get(expr) {
            Expr::Sort(level) => DomainPart::Sort(self.scope.sort(level)?),
            Expr::Const { name, ref levels } => {
                DomainPart::Constant(name, self.store.instance(&mut self.scope, levels)?)
            }
            _ => DomainPart::Expression(expr.index()),
        })
    }

    fn infer_sort(&mut self, level: LevelId) -> Checked<(Id, usize)> {
        let sort = self.scope.sort(level)?;
        let successor = self.scope.successor(sort)?;
        Ok((self.store.intern(Node::Sort(sort)), successor))
    }

    fn compound_domain(
        &mut self,
        expr: ExprId,
        fuel: usize,
        closed: &mut ClosedDomains,
    ) -> Checked<(Id, usize)> {
        if fuel >= 2
            && let Expr::App { function, argument } = *self.store.arena.get(expr)
            && let Expr::Sort(level) = *self.store.arena.get(argument)
            && let Expr::Const { name, levels } = self.store.arena.get(function)
            && let Some(decl) = self.store.declarations.get(name)
            && let Some(domain) = decl.sort_identity_domain(self.store.arena)
        {
            if levels.len() != decl.params.len() {
                return Err(Invalid("universe arity mismatch"));
            }
            for &argument in levels {
                self.scope.normalize(argument)?;
            }
            let slots = match closed.identities.entry(*name) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    self.store.visit()?;
                    entry.insert(self.scope.parameter_slots(domain, &decl.params)?)
                }
            };
            let arguments: Vec<_> = slots.iter().map(|&slot| levels[slot]).collect();
            let instance = self.store.instance(&mut self.scope, &arguments)?;
            let key = (
                DomainPart::Identity(*name, instance),
                Some(DomainPart::Sort(self.scope.sort(level)?)),
            );
            let entry = match closed.judgments.entry(key) {
                Entry::Occupied(entry) => return Ok(*entry.get()),
                Entry::Vacant(entry) => entry,
            };
            let params: Vec<_> = slots.iter().map(|&slot| decl.params[slot]).collect();
            self.scope.charge_arguments(&arguments)?;
            let expected = self
                .scope
                .with_arguments(&params, &arguments, |scope| scope.sort(domain))?;
            let checked = self.infer_sort(level)?;
            if checked.1 != expected {
                return Err(Invalid("product type mismatch"));
            }
            return Ok(*entry.insert(checked));
        }
        self.general_domain(expr, fuel, closed)
    }

    fn domain(
        &mut self,
        expr: ExprId,
        fuel: usize,
        closed: &mut ClosedDomains,
    ) -> Checked<(Id, usize)> {
        if let Some((previous, judgment)) = closed.last
            && previous == expr
        {
            return Ok(judgment);
        }
        let judgment = if let Expr::Sort(level) = *self.store.arena.get(expr) {
            if closed.sorts.is_empty() {
                self.store.step(fuel)?;
            }
            match closed.sorts.entry(self.scope.sort(level)?) {
                Entry::Occupied(entry) => *entry.get(),
                Entry::Vacant(entry) => *entry.insert(self.infer_sort(level)?),
            }
        } else {
            self.compound_domain(expr, fuel, closed)?
        };
        if self.lets.is_empty() && self.store.loose[judgment.0] == 0 {
            closed.last = Some((expr, judgment));
        }
        Ok(judgment)
    }

    fn general_domain(
        &mut self,
        expr: ExprId,
        fuel: usize,
        closed: &mut ClosedDomains,
    ) -> Checked<(Id, usize)> {
        if !self.lets.is_empty() {
            return self.infer_type(expr, fuel);
        }
        let key = match *self.store.arena.get(expr) {
            Expr::App { function, argument } => (
                self.domain_part(function)?,
                Some(self.domain_part(argument)?),
            ),
            _ => (self.domain_part(expr)?, None),
        };
        let judgment = match closed.judgments.entry(key) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let checked = self.infer_type(expr, fuel)?;
                if self.store.loose[checked.0] != 0 {
                    return Ok(checked);
                }
                *entry.insert(checked)
            }
        };
        Ok(judgment)
    }

    fn telescope_domain(&mut self, expr: ExprId, closed: &mut ClosedDomains) -> Checked<Id> {
        let Expr::Sort(level) = *self.store.arena.get(expr) else {
            return Ok(self.domain(expr, DEPTH, closed)?.0);
        };
        if let Some((previous, term)) = closed.last_sort {
            if previous == level {
                return Ok(term);
            }
        } else {
            self.store.step(DEPTH)?;
        }
        let term = self.store.intern(Node::Sort(self.scope.sort(level)?));
        closed.last_sort = Some((level, term));
        Ok(term)
    }

    pub(crate) fn push_telescope(
        &mut self,
        domains: &[ExprId],
        parameters: &[ExprId],
    ) -> Checked<()> {
        self.checked(|checker| checker.telescope(domains, parameters))
    }

    fn telescope(&mut self, domains: &[ExprId], parameters: &[ExprId]) -> Checked<()> {
        if domains.len() < parameters.len() {
            return Err(Invalid("missing inductive parameters"));
        }
        let mut closed = ClosedDomains::default();
        for (slot, &actual) in domains.iter().enumerate() {
            let term = self.telescope_domain(actual, &mut closed)?;
            if let Some(&expected) = parameters.get(slot)
                && expected != actual
            {
                let other = self.telescope_domain(expected, &mut closed)?;
                self.store
                    .compare(&mut self.scope, term, other)
                    .map_err(|error| match error {
                        CONVERSION => Unsupported("parameter requires conversion"),
                        error => error,
                    })?;
            }
            self.context.push(term);
        }
        Ok(())
    }

    pub(crate) fn push_type(&mut self, domain: ExprId) -> Checked<usize> {
        self.checked(|checker| {
            let (term, ty) = checker.infer(domain, DEPTH)?;
            checker
                .store
                .expose(&mut checker.scope, ty)?
                .bind_domain(term, &mut checker.context)
        })
    }

    pub(crate) fn ensure_sort(&mut self, expr: ExprId) -> Checked<usize> {
        self.checked(|checker| Ok(checker.infer_type(expr, DEPTH)?.1))
    }

    fn checked<T>(&mut self, check: impl FnOnce(&mut Self) -> Checked<T>) -> Checked<T> {
        let prefix = self.context.len();
        let result = check(self);
        if result.is_ok() {
            for id in self.projections.drain(..) {
                self.store.arena.checked_projection(id);
            }
        } else {
            self.context.truncate(prefix);
            self.projections.clear();
        }
        result
    }

    fn apply_type(&mut self, function_ty: Id, argument: Id, ty: Id) -> Checked<Id> {
        let head = self.store.whnf(&mut self.scope, function_ty)?;
        let (body, edit) =
            self.store.nodes[head].application(argument, ty, |actual, expected| {
                self.store.compare(&mut self.scope, actual, expected)
            })?;
        self.store.rewrite(body, edit)
    }

    pub(crate) fn check_indices(
        &mut self,
        domains: &[ExprId],
        indices: &[ExprId],
        fields: usize,
        universe: usize,
    ) -> Checked<()> {
        self.checked(|checker| checker.indices(domains, indices, fields, universe))
    }

    fn indices(
        &mut self,
        domains: &[ExprId],
        indices: &[ExprId],
        fields: usize,
        universe: usize,
    ) -> Checked<()> {
        if domains.is_empty() && indices.is_empty() {
            return Ok(());
        }
        let mut ty = self.store.intern(Node::Sort(universe));
        for &domain in domains.iter().rev() {
            self.store.visit()?;
            let domain = self.store.lower(&mut self.scope, domain, DEPTH - 1, None)?;
            ty = self.store.intern(Node::Pi(domain, ty));
        }
        if fields != 0 {
            ty = self.store.rewrite(ty, Edit::Lift(fields))?;
        }
        for &index in indices {
            let (argument, actual) = self.infer(index, DEPTH - 1)?;
            ty = self.apply_type(ty, argument, actual)?;
        }
        self.store.expose(&mut self.scope, ty)?.universe()?;
        Ok(())
    }

    fn product(&mut self, mut expr: ExprId, fuel: usize) -> Checked<(Id, Id)> {
        let mut binders = Vec::new();
        let mut levels = Vec::new();
        let mut closed = ClosedDomains::default();
        while let Expr::Pi { domain, body } = *self.store.arena.get(expr) {
            if !binders.is_empty() {
                self.store.visit()?;
            }
            let (domain, level) = self.domain(domain, fuel, &mut closed)?;
            self.context.push(domain);
            binders.push(domain);
            levels.push(level);
            expr = body;
        }
        let (mut term, ty) = self.infer(expr, fuel)?;
        let sort = self
            .store
            .expose(&mut self.scope, ty)?
            .product_sort(&levels, |domains, body| {
                self.scope.product_sort(domains, body)
            })?;
        for domain in binders.into_iter().rev() {
            term = self.store.intern(Node::Pi(domain, term));
        }
        Ok((term, self.store.intern(sort)))
    }

    fn infer(&mut self, expr: ExprId, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.store.step(fuel)?;
        let (term, ty) = match *self.store.arena.get(expr) {
            Expr::Sort(level) => {
                let (term, successor) = self.infer_sort(level)?;
                return Ok((term, self.store.intern(Node::Sort(successor))));
            }
            Expr::BVar(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                let ty = self.store.rewrite(stored, Edit::Lift(shift))?;
                if let Some(&value) = self.lets.get(&(self.context.len() - shift)) {
                    return Ok((self.store.rewrite(value, Edit::Lift(shift))?, ty));
                }
                (Node::Var(index), ty)
            }
            Expr::Const { name, ref levels } => {
                let decl = self
                    .families
                    .and_then(|group| group.get(&name))
                    .or_else(|| self.store.declarations.get(&name))
                    .ok_or(Invalid("unknown constant"))?;
                if levels.len() != decl.params.len() {
                    return Err(Invalid("universe arity mismatch"));
                }
                let instance = self.store.instance(&mut self.scope, levels)?;
                let entry = match self.constants.entry((name, instance)) {
                    Entry::Occupied(entry) => return Ok(*entry.get()),
                    Entry::Vacant(entry) => entry,
                };
                let node = self
                    .store
                    .constant(&mut self.scope, name, levels, instance)?;
                let lower = |scope: &mut Scope| {
                    self.store
                        .lower(scope, decl.ty, DEPTH, Some(&mut HashMap::new()))
                };
                let ty = if levels.is_empty() {
                    self.scope.with_arguments(&decl.params, levels, lower)?
                } else {
                    DeclaredType::instantiate(
                        self.declared_types.entry(name),
                        &mut self.scope,
                        &decl.params,
                        levels,
                        lower,
                    )?
                };
                let judgment = (self.store.intern(node), ty);
                entry.insert(judgment);
                return Ok(judgment);
            }
            Expr::Pi { .. } => {
                let start = self.context.len();
                let result = self.product(expr, fuel);
                self.context.truncate(start);
                return result;
            }
            Expr::Lam { domain, body } => {
                let (domain, ty) = self.infer(domain, fuel)?;
                self.store
                    .expose(&mut self.scope, ty)?
                    .bind_domain(domain, &mut self.context)?;
                let result = self.infer(body, fuel);
                self.context.pop();
                let (body, ty) = result?;
                (
                    Node::Lam(domain, body),
                    self.store.intern(Node::Pi(domain, ty)),
                )
            }
            Expr::App { function, argument } => {
                let (head, arguments) = self.store.spine(function, argument)?;
                let (mut function, mut function_ty) = self.infer(head, fuel)?;
                for argument in arguments.into_iter().rev() {
                    let (argument, ty) = self.infer(argument, fuel)?;
                    function_ty = self.apply_type(function_ty, argument, ty)?;
                    let applied = self.store.application(function, argument);
                    function = self.store.intern(applied);
                }
                return Ok((function, function_ty));
            }
            Expr::Let { ty, value, body } => {
                let (annotation, _) = self.infer_type(ty, fuel)?;
                let (value, actual) = self.infer(value, fuel)?;
                self.store.compare(&mut self.scope, actual, annotation)?;
                let slot = self.context.len();
                self.lets.insert(slot, value);
                self.context.push(annotation);
                let result = self.infer(body, fuel);
                self.context.pop();
                self.lets.remove(&slot);
                let (body, ty) = result?;
                (
                    Node::Let(annotation, value, body),
                    self.store.rewrite(ty, Edit::Substitute(value))?,
                )
            }
            Expr::Proj {
                owner,
                index,
                receiver,
            } => {
                let (receiver, field) = self.project(owner, index, receiver, fuel)?;
                self.projections.push(expr);
                (Node::Proj(owner, index, receiver), field)
            }
        };
        Ok((self.store.intern(term), ty))
    }
}

pub(super) fn check(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
    theorem: bool,
) -> Checked<()> {
    let mut checker = Checker::new(arena, declarations, &declaration.params)?;
    checker.checked(|checker| {
        let (expected, level) = checker.infer_type(declaration.ty, DEPTH)?;
        if theorem && level != 0 {
            return Err(Invalid("expected a proposition"));
        }
        let (_, actual) = checker.infer(declaration.value, DEPTH)?;
        checker.store.compare(&mut checker.scope, actual, expected)
    })
}
