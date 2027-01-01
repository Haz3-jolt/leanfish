use super::Declarations;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, NameId, Signature, Theorem};
use std::collections::HashMap;

mod projection;
#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub(super) const DOMAIN: CheckError = Unsupported("product as a binder domain");
const LIMIT: CheckError = Unsupported("scoped product limit");
const CONVERSION: CheckError = Unsupported("product requires conversion");
pub(crate) const DEPTH: usize = 128;

pub(crate) type Id = usize;
pub(crate) type Checked<T> = Result<T, CheckError>;
type Instance = Option<(NameId, usize)>;

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Node {
    Sort(usize),
    Var(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
    Const(NameId, usize),
    Let(Id, Id, Id),
    Proj(NameId, usize, Id),
}

impl Node {
    fn universe(self) -> Checked<usize> {
        match self {
            Self::Sort(level) => Ok(level),
            Self::App(..) | Self::Const(..) | Self::Proj(..) => Err(CONVERSION),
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
        convert: impl FnOnce(Id, Id) -> Checked<()>,
    ) -> Checked<(Id, Edit)> {
        match self {
            Self::Pi(domain, body) => {
                convert(actual, domain)?;
                Ok((body, Edit::Substitute(argument)))
            }
            Self::App(..) | Self::Const(..) | Self::Proj(..) => Err(CONVERSION),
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
            Self::Sort(_) | Self::Var(_) | Self::Const(..) => self,
        })
    }
}

fn binding(context: &[Id], index: usize) -> Checked<(Id, usize)> {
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
    arena: &'a Arena,
    declarations: &'a Declarations,
    pub(crate) families: Option<&'a Declarations>,
    pub(crate) scope: Scope<'a>,
    levels: Vec<Vec<usize>>,
    instances: HashMap<Vec<usize>, usize>,
    lowered: HashMap<(u32, Instance), Id>,
    projections: Vec<ExprId>,
    nodes: Vec<Node>,
    rigid: Vec<bool>,
    ids: HashMap<Node, Id>,
    context: Vec<Id>,
    remaining: usize,
    prepaid_inference: usize,
}

impl<'a> Checker<'a> {
    pub(crate) fn new(
        arena: &'a Arena,
        declarations: &'a Declarations,
        params: &[NameId],
    ) -> Checked<Self> {
        Ok(Self {
            arena,
            declarations,
            families: None,
            scope: Scope::new(&arena.levels, params)?,
            levels: Vec::new(),
            instances: HashMap::new(),
            lowered: HashMap::new(),
            projections: Vec::new(),
            nodes: Vec::new(),
            rigid: Vec::new(),
            ids: HashMap::new(),
            context: Vec::new(),
            remaining: 100_000,
            prepaid_inference: 0,
        })
    }

    fn lookup(&self, name: NameId) -> Checked<&'a Signature> {
        self.families
            .and_then(|table| table.get(&name))
            .or_else(|| self.declarations.get(&name))
            .ok_or(Invalid("unknown constant"))
    }

    fn intern(&mut self, node: Node) -> Id {
        *self.ids.entry(node).or_insert_with(|| {
            let id = self.nodes.len();
            self.rigid.push(match node {
                Node::Sort(_) | Node::Var(_) => true,
                Node::Pi(domain, body) => self.rigid[domain] && self.rigid[body],
                _ => false,
            });
            self.nodes.push(node);
            id
        })
    }

    fn charge(&mut self, work: usize) -> Checked<()> {
        self.remaining = self.remaining.checked_sub(work).ok_or(LIMIT)?;
        Ok(())
    }

    fn step(&mut self, fuel: usize) -> Checked<usize> {
        self.charge(1)?;
        fuel.checked_sub(1).ok_or(LIMIT)
    }

    fn charge_lowering(&mut self, instance: Instance) -> Checked<()> {
        self.charge(1)?;
        if instance.is_none() {
            self.prepaid_inference += 1;
        }
        Ok(())
    }

    fn charge_inference(&mut self) -> Checked<()> {
        if self.prepaid_inference == 0 {
            return self.charge(1);
        }
        self.prepaid_inference -= 1;
        Ok(())
    }

    fn rewrite(&mut self, id: Id, edit: Edit, depth: usize, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match self.nodes[id] {
            Node::Sort(_) | Node::Const(..) => return Ok(id),
            Node::Var(index) => edit.variable(index, depth, |argument, shift| {
                let lifted = self.rewrite(argument, Edit::Lift(shift), 0, fuel)?;
                Ok(self.nodes[lifted])
            })?,
            node => node.map_children(depth, |child, cutoff| {
                self.rewrite(child, edit, cutoff, fuel)
            })?,
        };
        Ok(self.intern(node))
    }

    fn lift(&mut self, term: Id, shift: usize) -> Checked<Id> {
        self.rewrite(term, Edit::Lift(shift), 0, DEPTH)
    }

    fn instantiate(&mut self, body: Id, argument: Id) -> Checked<Id> {
        self.rewrite(body, Edit::Substitute(argument), 0, DEPTH)
    }

    pub(crate) fn lower(&mut self, expr: ExprId, fuel: usize) -> Checked<Id> {
        self.prepaid_inference = 0;
        self.lower_in(expr, fuel, None)
    }

    fn lower_in(&mut self, expr: ExprId, fuel: usize, instance: Instance) -> Checked<Id> {
        self.charge_lowering(instance)?;
        let fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
        let key = (expr.index(), instance);
        if let Some(&id) = self.lowered.get(&key) {
            return Ok(id);
        }
        let node = match *self.arena.get(expr) {
            Expr::Sort(level) => Node::Sort(self.scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Const { name, ref levels } => {
                if self.lookup(name)?.params.len() != levels.len() {
                    return Err(Invalid("universe arity mismatch"));
                }
                self.charge(levels.len())?;
                let sorts = levels
                    .iter()
                    .map(|&level| self.scope.sort(level))
                    .collect::<Checked<Vec<_>>>()?;
                let instance = self.instances.entry(sorts).or_insert_with_key(|sorts| {
                    self.levels.push(sorts.clone());
                    self.levels.len() - 1
                });
                Node::Const(name, *instance)
            }
            Expr::Pi { domain, mut body } => {
                let domain = self.lower_in(domain, fuel, instance)?;
                let mut tail = Vec::new();
                while let Expr::Pi { domain, body: rest } = *self.arena.get(body)
                    && !self.lowered.contains_key(&(body.index(), instance))
                {
                    self.charge_lowering(instance)?;
                    tail.push((body.index(), self.lower_in(domain, fuel, instance)?));
                    body = rest;
                }
                let mut result = self.lower_in(body, fuel, instance)?;
                for (index, domain) in tail.into_iter().rev() {
                    result = self.intern(Node::Pi(domain, result));
                    self.lowered.insert((index, instance), result);
                }
                Node::Pi(domain, result)
            }
            Expr::Lam { domain, body } => Node::Lam(
                self.lower_in(domain, fuel, instance)?,
                self.lower_in(body, fuel, instance)?,
            ),
            Expr::App { function, argument } => Node::App(
                self.lower_in(function, fuel, instance)?,
                self.lower_in(argument, fuel, instance)?,
            ),
            Expr::Let { ty, value, body } => Node::Let(
                self.lower_in(ty, fuel, instance)?,
                self.lower_in(value, fuel, instance)?,
                self.lower_in(body, fuel, instance)?,
            ),
            Expr::Proj {
                owner,
                index,
                receiver,
            } => {
                self.projections.push(expr);
                Node::Proj(owner, index, self.lower_in(receiver, fuel, instance)?)
            }
        };
        let id = self.intern(node);
        self.lowered.insert(key, id);
        Ok(id)
    }

    fn instance(&mut self, expr: ExprId, signature: &Signature, levels: usize) -> Checked<Id> {
        let caller = self
            .scope
            .enter_sorts(&signature.params, &self.levels[levels])?;
        let result = self.lower_in(expr, DEPTH, Some((signature.name, levels)));
        self.scope.restore(caller);
        result
    }

    fn whnf(&mut self, term: Id, fuel: usize) -> Checked<Id> {
        if let Node::Const(name, levels) = self.nodes[term] {
            let signature = self.lookup(name)?;
            if let Some(body) = signature.body {
                let fuel = self.step(fuel)?;
                let reduced = self.instance(body, signature, levels)?;
                return self.whnf(reduced, fuel);
            }
        }
        if let Node::App(function, argument) = self.nodes[term]
            && let Node::Const(name, _) = self.nodes[function]
            && self.lookup(name)?.identity_domain(self.arena).is_some()
        {
            let fuel = self.step(fuel)?;
            return self.whnf(argument, fuel);
        }
        if let Node::Let(_, value, body) = self.nodes[term] {
            let fuel = self.step(fuel)?;
            let reduced = self.instantiate(body, value)?;
            return self.whnf(reduced, fuel);
        }
        Ok(term)
    }

    fn defeq(&mut self, left: Id, right: Id, fuel: usize) -> Checked<bool> {
        if left == right {
            return Ok(true);
        }
        if self.rigid[left] && self.rigid[right] {
            return Ok(false);
        }
        let fuel = self.step(fuel)?;
        let left = self.whnf(left, fuel)?;
        let right = self.whnf(right, fuel)?;
        if left == right {
            return Ok(true);
        }
        match (self.nodes[left], self.nodes[right]) {
            (Node::Pi(domain, body), Node::Pi(other, result)) => {
                Ok(self.defeq(domain, other, fuel)? && self.defeq(body, result, fuel)?)
            }
            (Node::App(..) | Node::Const(..) | Node::Proj(..), _)
            | (_, Node::App(..) | Node::Const(..) | Node::Proj(..)) => Err(CONVERSION),
            _ => Ok(false),
        }
    }

    fn convert(&mut self, actual: Id, expected: Id, fuel: usize) -> Checked<()> {
        if !self.defeq(actual, expected, fuel)? {
            return Err(Invalid("product type mismatch"));
        }
        Ok(())
    }

    fn type_head(&mut self, term: Id, fuel: usize) -> Checked<Node> {
        let ty = self.infer(term, fuel)?;
        let head = self.whnf(ty, fuel)?;
        Ok(self.nodes[head])
    }

    pub(crate) fn infer(&mut self, term: Id, fuel: usize) -> Checked<Id> {
        self.charge_inference()?;
        let fuel = fuel.checked_sub(1).ok_or(LIMIT)?;
        match self.nodes[term] {
            Node::Sort(sort) => {
                let successor = self.scope.successor(sort)?;
                Ok(self.intern(Node::Sort(successor)))
            }
            Node::Var(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                self.lift(stored, shift)
            }
            Node::Const(name, levels) => {
                let signature = self.lookup(name)?;
                self.instance(signature.ty, signature, levels)
            }
            Node::Pi(domain, body) => {
                let start = self.context.len();
                let result = self.infer_product(domain, body, fuel);
                self.context.truncate(start);
                result
            }
            Node::Lam(domain, body) => {
                self.bind(domain, fuel)?;
                let result = self.infer(body, fuel);
                self.context.pop();
                Ok(self.intern(Node::Pi(domain, result?)))
            }
            Node::App(function, argument) => {
                let head = self.type_head(function, fuel)?;
                let actual = self.infer(argument, fuel)?;
                let (body, edit) = head.application(argument, actual, |ty, domain| {
                    self.convert(ty, domain, fuel)
                })?;
                self.rewrite(body, edit, 0, DEPTH)
            }
            Node::Let(ty, value, body) => {
                self.type_head(ty, fuel)?.universe()?;
                self.check_value(value, ty, fuel)?;
                let body = self.instantiate(body, value)?;
                self.infer(body, fuel)
            }
            Node::Proj(owner, index, receiver) => self.project(owner, index, receiver, fuel),
        }
    }

    fn infer_product(&mut self, domain: Id, mut body: Id, fuel: usize) -> Checked<Id> {
        let mut levels = vec![self.bind(domain, fuel)?];
        while let Node::Pi(domain, rest) = self.nodes[body] {
            self.charge_inference()?;
            levels.push(self.bind(domain, fuel)?);
            body = rest;
        }
        let sort = self
            .type_head(body, fuel)?
            .product_sort(&levels, |domains, result| {
                self.scope.product_sort(domains, result)
            })?;
        Ok(self.intern(sort))
    }

    fn bind(&mut self, domain: Id, fuel: usize) -> Checked<usize> {
        self.type_head(domain, fuel)?
            .bind_domain(domain, &mut self.context)
    }

    fn check_value(&mut self, value: Id, expected: Id, fuel: usize) -> Checked<()> {
        let actual = self.infer(value, fuel)?;
        self.convert(actual, expected, fuel)
    }

    fn begin(&mut self) {
        self.lowered.clear();
        self.projections.clear();
    }

    fn complete(&mut self) {
        for id in self.projections.drain(..) {
            self.arena.checked_projection(id);
        }
    }

    pub(crate) fn push_type(&mut self, domain: ExprId) -> Checked<usize> {
        self.begin();
        let domain = self.lower(domain, DEPTH)?;
        let level = self.bind(domain, DEPTH)?;
        self.complete();
        Ok(level)
    }

    pub(crate) fn ensure_sort(&mut self, ty: ExprId) -> Checked<usize> {
        let level = self.push_type(ty)?;
        self.context.pop();
        Ok(level)
    }

    pub(crate) fn check(&mut self, value: ExprId, ty: ExprId, theorem: bool) -> Checked<()> {
        self.begin();
        let expected = self.lower(ty, DEPTH)?;
        let level = self.type_head(expected, DEPTH)?.universe()?;
        if theorem && level != 0 {
            return Err(Invalid("expected a proposition"));
        }
        let term = self.lower(value, DEPTH)?;
        self.check_value(term, expected, DEPTH)?;
        self.complete();
        Ok(())
    }
}

pub(super) fn check(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
    theorem: bool,
) -> Checked<()> {
    Checker::new(arena, declarations, &declaration.params)?.check(
        declaration.value,
        declaration.ty,
        theorem,
    )
}
