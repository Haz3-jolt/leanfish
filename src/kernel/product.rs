use super::Declarations;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::{LevelId, Scope};
use crate::natural::Natural;
use crate::term::{Arena, Expr, ExprId, NameId, Signature, Theorem};
use std::collections::{HashMap, hash_map::Entry};

mod conversion;
mod projection;
#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub(super) const DOMAIN: CheckError = Unsupported("product as a binder domain");
const LIMIT: CheckError = Unsupported("scoped product limit");
const CONVERSION: CheckError = Unsupported("product requires conversion");
const DEPTH: usize = 128;
pub(super) const VISITS: usize = 100_000;

type Id = usize;
type Checked<T> = Result<T, CheckError>;

#[derive(Clone, Copy)]
enum Input {
    Export(ExprId),
    Interned(Id),
}

impl From<ExprId> for Input {
    fn from(expr: ExprId) -> Self {
        Self::Export(expr)
    }
}

impl From<Id> for Input {
    fn from(term: Id) -> Self {
        Self::Interned(term)
    }
}

enum View<'a> {
    Nat(Natural),
    Sort(LevelId),
    Constant(NameId, &'a [LevelId]),
    NormalSort(usize),
    Instance(NameId, usize),
    Var(usize),
    Pi(Input, Input),
    Lam(Input, Input),
    App(Input, Input),
    Let(Input, Input, Input),
    Proj(NameId, usize, Input),
}

impl Input {
    fn view<'a>(self, store: &Store<'a>) -> View<'a> {
        use Input::{Export, Interned};
        match self {
            Export(expr) => match *store.arena.get(expr) {
                Expr::Nat(value) => View::Nat(value),
                Expr::Sort(level) => View::Sort(level),
                Expr::Const { name, ref levels } => View::Constant(name, levels),
                Expr::BVar(index) => View::Var(index),
                Expr::Pi { domain, body } => View::Pi(Export(domain), Export(body)),
                Expr::Lam { domain, body } => View::Lam(Export(domain), Export(body)),
                Expr::App { function, argument } => View::App(Export(function), Export(argument)),
                Expr::Let { ty, value, body } => View::Let(Export(ty), Export(value), Export(body)),
                Expr::Proj {
                    owner,
                    index,
                    receiver,
                } => View::Proj(owner, index, Export(receiver)),
            },
            Interned(term) => match store.nodes[term] {
                Node::Nat(value) => View::Nat(value),
                Node::Sort(sort) => View::NormalSort(sort),
                Node::Alias(name, levels)
                | Node::Const(name, levels)
                | Node::Definition(name, levels) => View::Instance(name, levels),
                Node::Var(index) => View::Var(index),
                Node::Pi(domain, body) => View::Pi(Interned(domain), Interned(body)),
                Node::Lam(domain, body) => View::Lam(Interned(domain), Interned(body)),
                Node::App(function, argument) => View::App(Interned(function), Interned(argument)),
                Node::Let(ty, value, body) => {
                    View::Let(Interned(ty), Interned(value), Interned(body))
                }
                Node::Proj(owner, index, receiver) => View::Proj(owner, index, Interned(receiver)),
            },
        }
    }
}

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
    Nat(Natural),
    Sort(usize),
    Alias(NameId, usize),
    Const(NameId, usize),
    Definition(NameId, usize),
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
            Self::Nat(_)
            | Self::Sort(_)
            | Self::Alias(..)
            | Self::Const(..)
            | Self::Definition(..) => 0,
        }
    }

    fn universe(self) -> Checked<usize> {
        match self {
            Self::Sort(level) => Ok(level),
            Self::App(..)
            | Self::Definition(..)
            | Self::Alias(..)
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
        substitutions: &mut Vec<Id>,
        compare: impl FnOnce(Id, Id, &[Id]) -> Checked<()>,
    ) -> Checked<Id> {
        match self {
            Self::Pi(domain, body) => {
                compare(actual, domain, substitutions)?;
                substitutions.push(argument);
                Ok(body)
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
            Self::Nat(_)
            | Self::Sort(_)
            | Self::Alias(..)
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
enum Edit<'a> {
    Lift(usize),
    Substitute(&'a [Id]),
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum RootEdit {
    Lift(usize),
    Substitute(Id),
}

impl Edit<'_> {
    fn root_key(self, root: Id) -> Option<(Id, RootEdit)> {
        let operation = match self {
            Self::Lift(shift) => RootEdit::Lift(shift),
            Self::Substitute(&[argument]) => RootEdit::Substitute(argument),
            Self::Substitute(_) => return None,
        };
        Some((root, operation))
    }

    fn unaffected(self, bound: usize, depth: usize) -> bool {
        bound <= depth || matches!(self, Self::Lift(0))
    }

    fn variable(
        self,
        index: usize,
        depth: usize,
        replace: impl FnOnce(Id, usize) -> Checked<Node>,
    ) -> Checked<Node> {
        let Some(offset) = index.checked_sub(depth) else {
            return Ok(Node::Var(index));
        };
        match self {
            Self::Lift(shift) => Ok(Node::Var(index.checked_add(shift).ok_or(LIMIT)?)),
            Self::Substitute(arguments) if offset < arguments.len() => {
                replace(arguments[arguments.len() - 1 - offset], depth)
            }
            Self::Substitute(arguments) => Ok(Node::Var(index - arguments.len())),
        }
    }
}

pub(crate) struct Checker<'a> {
    pub(crate) families: Option<&'a Declarations>,
    pub(crate) scope: Scope<'a>,
    context: Vec<Id>,
    lets: HashMap<usize, Id>,
    pending: Vec<ExprId>,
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
    rewrites: HashMap<(Id, RootEdit), Id>,
    instances: HashMap<Vec<usize>, usize>,
    levels: Vec<Vec<usize>>,
    lowered: HashMap<(NameId, usize, u32), Id>,
    aliases: HashMap<NameId, SortAlias>,
    remaining: usize,
}

struct SortAlias {
    level: LevelId,
    slots: Vec<usize>,
    params: Vec<NameId>,
    sorts: HashMap<Vec<usize>, usize>,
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

    fn constant(&self, name: NameId, instance: usize) -> Checked<Node> {
        let declaration = self.declarations.get(&name);
        if let Some(decl) = declaration
            && let Some(body) = decl.body
            && matches!(self.arena.get(body), Expr::Sort(_))
        {
            if self.levels[instance].len() != decl.params.len() {
                return Err(Invalid("universe arity mismatch"));
            }
            return Ok(Node::Alias(name, instance));
        }
        Ok(if declaration.is_some_and(|decl| decl.body.is_some()) {
            Node::Definition(name, instance)
        } else {
            Node::Const(name, instance)
        })
    }

    fn is_identity(&self, function: Id) -> bool {
        let Node::Definition(name, _) = self.nodes[function] else {
            return false;
        };
        self.declarations
            .get(&name)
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
            Expr::Nat(value) => Node::Nat(value),
            Expr::Sort(level) => Node::Sort(scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Const { name, ref levels } => {
                let instance = self.instance(scope, levels)?;
                scope.charge_arguments(levels)?;
                self.constant(name, instance)?
            }
            Expr::Pi { domain, mut body } | Expr::Lam { domain, mut body } => {
                let lambda = matches!(self.arena.get(expr), Expr::Lam { .. });
                let mut domains = vec![lower(self, domain)?];
                loop {
                    let (domain, rest) = match *self.arena.get(body) {
                        Expr::Pi { domain, body } if !lambda => (domain, body),
                        Expr::Lam { domain, body } if lambda => (domain, body),
                        _ => break,
                    };
                    self.visit()?;
                    domains.push(lower(self, domain)?);
                    body = rest;
                }
                let mut result = lower(self, body)?;
                let binder = if lambda { Node::Lam } else { Node::Pi };
                for domain in domains.into_iter().rev() {
                    result = self.intern(binder(domain, result));
                }
                self.nodes[result]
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

    fn substitute(&mut self, root: Id, arguments: &[Id]) -> Checked<Id> {
        if arguments.is_empty() {
            return Ok(root);
        }
        self.rewrite(root, Edit::Substitute(arguments))
    }

    fn rewrite(&mut self, root: Id, edit: Edit<'_>) -> Checked<Id> {
        if edit.unaffected(self.loose[root], 0) {
            self.visit()?;
            return Ok(root);
        }
        let key = match self.nodes[root] {
            Node::Var(_) => None,
            _ => edit.root_key(root),
        };
        if let Some(key) = key
            && let Some(&result) = self.rewrites.get(&key)
        {
            self.visit()?;
            return Ok(result);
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
        let result = results.pop().ok_or(LIMIT)?;
        if let Some(key) = key {
            self.rewrites.insert(key, result);
        }
        Ok(result)
    }

    fn alias_sort(&mut self, scope: &mut Scope, name: NameId, instance: usize) -> Checked<usize> {
        let alias = match self.aliases.entry(name) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let decl = self.declarations.get(&name).ok_or(CONVERSION)?;
                let Expr::Sort(level) = *self.arena.get(decl.body.ok_or(CONVERSION)?) else {
                    return Err(CONVERSION);
                };
                let slots = scope.parameter_slots(level, &decl.params)?;
                entry.insert(SortAlias {
                    level,
                    params: slots.iter().map(|&slot| decl.params[slot]).collect(),
                    slots,
                    sorts: HashMap::new(),
                })
            }
        };
        let arguments = alias.slots.iter().map(|&slot| self.levels[instance][slot]);
        match alias.sorts.entry(arguments.collect()) {
            Entry::Occupied(entry) => Ok(*entry.get()),
            Entry::Vacant(entry) => {
                let sort = scope.instantiate_sort(&alias.params, entry.key(), alias.level)?;
                Ok(*entry.insert(sort))
            }
        }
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
            pending: Vec::new(),
            constants: HashMap::new(),
            declared_types: HashMap::new(),
            store: Store {
                arena,
                declarations,
                nodes: Vec::new(),
                loose: Vec::new(),
                rigid: Vec::new(),
                ids: HashMap::new(),
                rewrites: HashMap::new(),
                instances: HashMap::new(),
                levels: vec![Vec::new()],
                lowered: HashMap::new(),
                aliases: HashMap::new(),
                remaining: VISITS,
            },
        })
    }

    fn lookup(&self, name: NameId) -> Checked<&'a Signature> {
        self.families
            .and_then(|group| group.get(&name))
            .or_else(|| self.store.declarations.get(&name))
            .ok_or(Invalid("unknown constant"))
    }

    fn instance(&mut self, expr: ExprId, signature: &Signature, levels: usize) -> Checked<Id> {
        self.store
            .instantiate_signature(&mut self.scope, signature, expr, levels)
    }

    fn reduce(&mut self, ty: Id, fuel: usize) -> Checked<Id> {
        match self.store.nodes[ty] {
            Node::Alias(..)
            | Node::Definition(..)
            | Node::Let(..)
            | Node::App(..)
            | Node::Proj(..) => self.whnf(ty, fuel),
            _ => Ok(ty),
        }
    }

    fn expose(&mut self, ty: Id, fuel: usize) -> Checked<Node> {
        let head = self.reduce(ty, fuel)?;
        Ok(self.store.nodes[head])
    }

    fn compare(&mut self, actual: Id, expected: Id, fuel: usize) -> Checked<()> {
        if actual == expected {
            return Ok(());
        }
        if self.store.rigid[actual] && self.store.rigid[expected] {
            return Err(Invalid("product type mismatch"));
        }
        if self.defeq(actual, expected, fuel)? {
            Ok(())
        } else {
            Err(Invalid("product type mismatch"))
        }
    }

    fn infer_type(&mut self, domain: impl Into<Input>, fuel: usize) -> Checked<(Id, usize)> {
        let (term, ty) = self.infer(domain, fuel)?;
        Ok((term, self.expose(ty, fuel)?.universe()?))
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
                self.compare(term, other, DEPTH)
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
                .expose(ty, DEPTH)?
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
            for id in self.pending.drain(..) {
                self.store.arena.checked(id);
            }
        } else {
            self.context.truncate(prefix);
            self.pending.clear();
        }
        result
    }

    fn apply_argument(
        &mut self,
        mut ty: Id,
        (argument, actual): (Id, Id),
        substitutions: &mut Vec<Id>,
        fuel: usize,
    ) -> Checked<Id> {
        if !matches!(self.store.nodes[ty], Node::Pi(..)) {
            ty = self.store.substitute(ty, substitutions)?;
            substitutions.clear();
            ty = self.reduce(ty, fuel)?;
        }
        self.store.nodes[ty].application(
            argument,
            actual,
            substitutions,
            |actual, domain, prefix| {
                let expected = self.store.substitute(domain, prefix)?;
                self.compare(actual, expected, fuel)
            },
        )
    }

    // Each frame owns one function spine. Arguments share the caller's
    // context, but their substitutions must never escape into a parent.
    fn applications(&mut self, mut input: Input, fuel: usize) -> Checked<(Id, Id)> {
        struct Frame {
            function: Id,
            ty: Id,
            arguments: Vec<Input>,
            substitutions: Vec<Id>,
        }
        let mut stack = Vec::new();
        'descend: loop {
            while let View::App(mut head, argument) = input.view(&self.store) {
                if !stack.is_empty() {
                    self.store.visit()?;
                }
                let mut arguments = vec![argument];
                while let View::App(function, argument) = head.view(&self.store) {
                    self.store.visit()?;
                    arguments.push(argument);
                    head = function;
                }
                let (function, ty) = self.infer(head, fuel)?;
                input = arguments.pop().unwrap();
                stack.push(Frame {
                    function,
                    ty,
                    arguments,
                    substitutions: Vec::new(),
                });
            }
            let mut result = self.infer(input, fuel)?;
            while let Some(frame) = stack.last_mut() {
                frame.ty = self.apply_argument(frame.ty, result, &mut frame.substitutions, fuel)?;
                frame.function = self
                    .store
                    .intern(self.store.application(frame.function, result.0));
                if let Some(next) = frame.arguments.pop() {
                    input = next;
                    continue 'descend;
                }
                result = (
                    frame.function,
                    self.store.substitute(frame.ty, &frame.substitutions)?,
                );
                stack.pop();
            }
            return Ok(result);
        }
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
        let mut substitutions = Vec::new();
        for &index in indices {
            let argument = self.infer(index, DEPTH - 1)?;
            ty = self.apply_argument(ty, argument, &mut substitutions, DEPTH - 1)?;
        }
        let ty = self.store.substitute(ty, &substitutions)?;
        self.expose(ty, DEPTH)?.universe()?;
        Ok(())
    }

    fn product(&mut self, mut expr: Input, fuel: usize) -> Checked<(Id, Id)> {
        let mut binders = Vec::new();
        let mut levels = Vec::new();
        let mut closed = ClosedDomains::default();
        while let View::Pi(domain, body) = expr.view(&self.store) {
            if !binders.is_empty() {
                self.store.visit()?;
            }
            let (domain, level) = match domain {
                Input::Export(id) => self.domain(id, fuel, &mut closed)?,
                Input::Interned(_) => self.infer_type(domain, fuel)?,
            };
            self.context.push(domain);
            binders.push(domain);
            levels.push(level);
            expr = body;
        }
        let (mut term, ty) = self.infer(expr, fuel)?;
        let sort = self
            .expose(ty, fuel)?
            .product_sort(&levels, |domains, body| {
                self.scope.product_sort(domains, body)
            })?;
        for domain in binders.into_iter().rev() {
            term = self.store.intern(Node::Pi(domain, term));
        }
        Ok((term, self.store.intern(sort)))
    }

    fn lambda(&mut self, mut expr: Input, fuel: usize) -> Checked<(Id, Id)> {
        let start = self.context.len();
        while let View::Lam(domain, body) = expr.view(&self.store) {
            if self.context.len() != start {
                self.store.visit()?;
            }
            let (domain, ty) = self.infer(domain, fuel)?;
            self.expose(ty, fuel)?
                .bind_domain(domain, &mut self.context)?;
            expr = body;
        }
        let (mut term, mut ty) = self.infer(expr, fuel)?;
        for &domain in self.context[start..].iter().rev() {
            term = self.store.intern(Node::Lam(domain, term));
            ty = self.store.intern(Node::Pi(domain, ty));
        }
        Ok((term, ty))
    }

    fn infer(&mut self, input: impl Into<Input>, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.store.step(fuel)?;
        let expr = input.into();
        let (term, ty) = match expr.view(&self.store) {
            View::Nat(value) => {
                let instance = self.store.instance(&mut self.scope, &[])?;
                let ty = self.store.intern(Node::Const(value.family, instance));
                (Node::Nat(value), ty)
            }
            View::Sort(level) => {
                let (term, successor) = self.infer_sort(level)?;
                return Ok((term, self.store.intern(Node::Sort(successor))));
            }
            View::NormalSort(sort) => {
                let successor = self.scope.successor(sort)?;
                (Node::Sort(sort), self.store.intern(Node::Sort(successor)))
            }
            View::Instance(name, levels) => {
                if let Some(&judgment) = self.constants.get(&(name, levels)) {
                    return Ok(judgment);
                }
                let decl = self.lookup(name)?;
                let ty = self.instance(decl.ty, decl, levels)?;
                let Input::Interned(term) = expr else {
                    unreachable!()
                };
                return Ok((term, ty));
            }
            View::Var(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                let ty = self.store.rewrite(stored, Edit::Lift(shift))?;
                if let Some(&value) = self.lets.get(&(self.context.len() - shift)) {
                    return Ok((self.store.rewrite(value, Edit::Lift(shift))?, ty));
                }
                (Node::Var(index), ty)
            }
            View::Constant(name, levels) => {
                let decl = self.lookup(name)?;
                if levels.len() != decl.params.len() {
                    return Err(Invalid("universe arity mismatch"));
                }
                let instance = self.store.instance(&mut self.scope, levels)?;
                let entry = match self.constants.entry((name, instance)) {
                    Entry::Occupied(entry) => return Ok(*entry.get()),
                    Entry::Vacant(entry) => entry,
                };
                let node = self.store.constant(name, instance)?;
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
            View::Pi(..) | View::Lam(..) => {
                let start = self.context.len();
                let result = if matches!(expr.view(&self.store), View::Pi(..)) {
                    self.product(expr, fuel)
                } else {
                    self.lambda(expr, fuel)
                };
                self.context.truncate(start);
                return result;
            }
            View::App(..) => return self.applications(expr, fuel),
            View::Let(ty, value, body) => {
                let (annotation, _) = self.infer_type(ty, fuel)?;
                let (value, actual) = self.infer(value, fuel)?;
                self.compare(actual, annotation, fuel)?;
                let slot = self.context.len();
                self.lets.insert(slot, value);
                self.context.push(annotation);
                let result = self.infer(body, fuel);
                self.context.pop();
                self.lets.remove(&slot);
                let (body, ty) = result?;
                let ty = self.store.substitute(ty, &[value])?;
                (Node::Let(annotation, value, body), ty)
            }
            View::Proj(owner, index, receiver) => {
                let (receiver, ty) = self.infer(receiver, fuel)?;
                let field = self.projection_type(owner, index, receiver, ty, fuel)?;
                (Node::Proj(owner, index, receiver), field)
            }
        };
        if let Input::Export(id) = expr
            && matches!(term, Node::Let(..) | Node::Proj(..))
        {
            self.pending.push(id);
        }
        Ok((self.store.intern(term), ty))
    }
}

pub(super) fn recursor_arity(info: &crate::term::InductiveInfo) -> Checked<usize> {
    conversion::major_position(
        info.num_params,
        info.num_motives,
        info.num_minors,
        info.num_indices,
    )
    .and_then(|n| n.checked_add(1))
    .ok_or(Unsupported("recursor arity"))
}

// Keep the iterative compact continuation. Only the saturated recursor needs
// dependent inference. The scope owns the meaning of the sort IDs in context.
pub(super) fn recursor_judgment<'a>(
    arena: &'a Arena,
    simple: &mut super::Simple<'a>,
    scope: &mut Scope<'a>,
    context: &[super::BinderType],
    application: ExprId,
) -> Checked<(super::BinderType, Option<super::BinderType>)> {
    use super::BinderType;
    let mut checker = Checker::new(arena, simple.declarations, &[])?;
    for entry in context {
        let node = match *entry {
            BinderType::Sort(level) => Node::Sort(level),
            BinderType::Var(index) => Node::Var(index),
            BinderType::Arrow(from, to) => {
                let domain = checker.store.intern(Node::Var(from));
                let body = checker
                    .store
                    .intern(Node::Var(to.checked_add(1).ok_or(LIMIT)?));
                Node::Pi(domain, body)
            }
        };
        checker.context.push(checker.store.intern(node));
    }
    std::mem::swap(&mut checker.scope, scope);
    checker.store.remaining = simple.remaining;
    let result = (|| {
        let (value, ty) = checker.infer(application, DEPTH)?;
        let result = match checker.expose(ty, DEPTH)? {
            Node::Var(index) => (BinderType::Var(index), None),
            Node::Sort(level) => {
                let replacement = match checker.expose(value, DEPTH)? {
                    Node::Var(index) => Some(BinderType::Var(index)),
                    _ => None,
                };
                (BinderType::Sort(level), replacement)
            }
            _ => return Err(CONVERSION),
        };
        if !checker.pending.is_empty() {
            return Err(CONVERSION);
        }
        Ok(result)
    })();
    std::mem::swap(&mut checker.scope, scope);
    simple.remaining = checker.store.remaining;
    result
}

// The product was already checked in this exact context. Only reuse a
// domain if both annotations reference the very same exported expression.
fn aligned_domain(pi: ExprId, lam: ExprId, checked: Node) -> Option<(Id, Id)> {
    match checked {
        Node::Pi(domain, body) if pi == lam => Some((domain, body)),
        _ => None,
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
        let (mut expected, level) = checker.infer_type(declaration.ty, DEPTH)?;
        if theorem && level != 0 {
            return Err(Invalid("expected a proposition"));
        }
        let (mut ty, mut value) = (declaration.ty, declaration.value);
        while let (
            Expr::Pi { domain, body },
            Expr::Lam {
                domain: annotation,
                body: inner,
            },
        ) = (arena.get(ty), arena.get(value))
        {
            let Some((checked, next)) =
                aligned_domain(*domain, *annotation, checker.store.nodes[expected])
            else {
                break;
            };
            checker.store.visit()?;
            checker.context.push(checked);
            (ty, value, expected) = (*body, *inner, next);
        }
        let (_, actual) = checker.infer(value, DEPTH)?;
        checker.compare(actual, expected, DEPTH)
    })
}
