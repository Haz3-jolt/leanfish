use super::Declarations;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, NameId, Signature, Theorem};
use std::collections::HashMap;

mod conversion;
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

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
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
            Self::App(..) => Err(CONVERSION),
            _ => Err(Invalid("expected a type")),
        }
    }

    fn product_sort(
        self,
        domain_level: usize,
        imax: impl FnOnce(usize, usize) -> Checked<usize>,
    ) -> Checked<Node> {
        Ok(Self::Sort(imax(domain_level, self.universe()?)?))
    }

    fn application(
        self,
        argument: Id,
        actual: Id,
        check: impl FnOnce(Id, Id) -> Checked<()>,
    ) -> Checked<(Id, Edit)> {
        match self {
            Self::Pi(domain, body) => {
                check(actual, domain)?;
                Ok((body, Edit::Substitute(argument)))
            }
            Self::App(..) => Err(CONVERSION),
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

struct Checker<'a> {
    arena: &'a Arena,
    declarations: &'a Declarations,
    scope: Scope<'a>,
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    context: Vec<Id>,
    levels: Vec<Vec<usize>>,
    remaining: usize,
}

impl<'a> Checker<'a> {
    fn new(arena: &'a Arena, declarations: &'a Declarations, params: &[NameId]) -> Checked<Self> {
        Ok(Self {
            arena,
            declarations,
            scope: Scope::new(&arena.levels, params)?,
            nodes: Vec::new(),
            ids: HashMap::new(),
            context: Vec::new(),
            levels: Vec::new(),
            remaining: 100_000,
        })
    }
    fn intern(&mut self, node: Node) -> Id {
        *self.ids.entry(node).or_insert_with(|| {
            let id = self.nodes.len();
            self.nodes.push(node);
            id
        })
    }

    fn lookup(&self, name: NameId) -> Checked<&'a Signature> {
        self.declarations
            .get(&name)
            .ok_or(Invalid("unknown constant"))
    }

    fn step(&mut self, fuel: usize) -> Checked<usize> {
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        fuel.checked_sub(1).ok_or(LIMIT)
    }

    fn rewrite(&mut self, id: Id, edit: Edit, depth: usize, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match self.nodes[id] {
            Node::Sort(_) => return Ok(id),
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

    fn lift(&mut self, term: Id, by: usize) -> Checked<Id> {
        self.rewrite(term, Edit::Lift(by), 0, DEPTH)
    }

    fn instantiate(&mut self, body: Id, argument: Id) -> Checked<Id> {
        self.rewrite(body, Edit::Substitute(argument), 0, DEPTH)
    }

    fn instance(&mut self, expr: ExprId, params: &[NameId], levels: usize) -> Checked<Id> {
        let restore = self.scope.enter(params, &self.levels[levels])?;
        let result = self.lower(expr, DEPTH);
        restore(&mut self.scope);
        result
    }

    fn lower(&mut self, expr: ExprId, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match *self.arena.get(expr) {
            Expr::Sort(level) => Node::Sort(self.scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Const { name, ref levels } => {
                let decl = self.lookup(name)?;
                if decl.params.len() != levels.len() {
                    return Err(Invalid("universe arity mismatch"));
                }
                let actual = levels
                    .iter()
                    .map(|&level| self.scope.sort(level))
                    .collect::<Checked<Vec<_>>>()?;
                let index = self
                    .levels
                    .iter()
                    .position(|old| old == &actual)
                    .unwrap_or_else(|| {
                        self.levels.push(actual);
                        self.levels.len() - 1
                    });
                Node::Const(name, index)
            }
            Expr::Pi { domain, body } => {
                Node::Pi(self.lower(domain, fuel)?, self.lower(body, fuel)?)
            }
            Expr::Lam { domain, body } => {
                Node::Lam(self.lower(domain, fuel)?, self.lower(body, fuel)?)
            }
            Expr::App { function, argument } => {
                Node::App(self.lower(function, fuel)?, self.lower(argument, fuel)?)
            }
            Expr::Let { ty, value, body } => {
                self.arena.checked(expr);
                Node::Let(
                    self.lower(ty, fuel)?,
                    self.lower(value, fuel)?,
                    self.lower(body, fuel)?,
                )
            }
            Expr::Proj {
                owner,
                index,
                receiver,
            } => {
                self.arena.checked(expr);
                Node::Proj(owner, index, self.lower(receiver, fuel)?)
            }
        };
        Ok(self.intern(node))
    }

    fn sort_of(&mut self, term: Id, fuel: usize) -> Checked<usize> {
        let ty = self.infer(term, fuel)?;
        let head = self.whnf(ty, fuel)?;
        self.nodes[head].universe()
    }

    fn require(&mut self, actual: Id, expected: Id, fuel: usize) -> Checked<()> {
        self.defeq(actual, expected, fuel)?
            .then_some(())
            .ok_or(Invalid("product type mismatch"))
    }

    fn infer(&mut self, term: Id, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let ty = match self.nodes[term] {
            Node::Sort(sort) => Node::Sort(self.scope.successor(sort)?),
            Node::Var(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                return self.lift(stored, shift);
            }
            Node::Const(name, levels) => {
                let decl = self.lookup(name)?;
                return self.instance(decl.ty, &decl.params, levels);
            }
            binder @ (Node::Pi(domain, body) | Node::Lam(domain, body)) => {
                let level = self.sort_of(domain, fuel)?;
                self.context.push(domain);
                let result = self.infer(body, fuel);
                let result = if matches!(binder, Node::Pi(..)) {
                    result.and_then(|ty| self.whnf(ty, fuel)).and_then(|ty| {
                        self.nodes[ty].product_sort(level, |left, right| {
                            self.scope.product_sort(&[left], right)
                        })
                    })
                } else {
                    result.map(|ty| Node::Pi(domain, ty))
                };
                self.context.pop();
                result?
            }
            Node::App(function, argument) => {
                let ty = self.infer(function, fuel)?;
                let head = self.whnf(ty, fuel)?;
                let actual = self.infer(argument, fuel)?;
                let (body, edit) =
                    self.nodes[head].application(argument, actual, |ty, domain| {
                        self.require(ty, domain, fuel)
                    })?;
                return self.rewrite(body, edit, 0, DEPTH);
            }
            Node::Let(ty, value, body) => {
                self.sort_of(ty, fuel)?;
                let actual = self.infer(value, fuel)?;
                self.require(actual, ty, fuel)?;
                let body = self.instantiate(body, value)?;
                return self.infer(body, fuel);
            }
            Node::Proj(owner, index, receiver) => {
                return self.projection_type(owner, index, receiver, fuel);
            }
        };
        Ok(self.intern(ty))
    }

    fn projection_type(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: Id,
        fuel: usize,
    ) -> Checked<Id> {
        let ty = self.infer(receiver, fuel)?;
        let ty = self.whnf(ty, fuel)?;
        let (head, params) = self.spine(ty)?;
        let Node::Const(name, levels) = self.nodes[head] else {
            return Err(Invalid("projection receiver"));
        };
        let info = self
            .declarations
            .get(&owner)
            .and_then(|decl| decl.inductive.as_deref())
            .ok_or(Invalid("projection owner"))?;
        let [ctor] = &*info.constructors else {
            return Err(Invalid("not a structure"));
        };
        if !info.has_projections
            || info.family != owner
            || name != owner
            || info.num_indices != 0
            || params.len() != info.num_params
            || index >= ctor.num_fields
        {
            return Err(Invalid("projection instance"));
        }
        let ctor = self
            .declarations
            .get(&ctor.name)
            .ok_or(Unsupported("missing constructor"))?;
        let mut ty = self.instance(ctor.ty, &ctor.params, levels)?;
        for argument in params {
            let Node::Pi(_, body) = self.nodes[ty] else {
                return Err(Unsupported("constructor telescope"));
            };
            ty = self.instantiate(body, argument)?;
        }
        for field in 0..index {
            let Node::Pi(_, body) = self.nodes[ty] else {
                return Err(Unsupported("constructor telescope"));
            };
            let argument = self.intern(Node::Proj(owner, field, receiver));
            ty = self.instantiate(body, argument)?;
        }
        let Node::Pi(domain, _) = self.nodes[ty] else {
            return Err(Unsupported("constructor telescope"));
        };
        Ok(domain)
    }
}

pub(crate) fn check_constructor_parameters(
    arena: &Arena,
    declarations: &Declarations,
    family: &Signature,
    mut constructor: ExprId,
) -> Checked<ExprId> {
    let mut checker = Checker::new(arena, declarations, &family.params)?;
    let mut telescope = family.ty;
    while let Expr::Pi { domain, body } = *arena.get(telescope) {
        let Expr::Pi {
            domain: actual,
            body: rest,
        } = *arena.get(constructor)
        else {
            return Err(Invalid("missing constructor parameter"));
        };
        let expected = checker.lower(domain, DEPTH)?;
        let actual = checker.lower(actual, DEPTH)?;
        checker.sort_of(actual, DEPTH)?;
        if !checker.defeq(actual, expected, DEPTH)? {
            return Err(Invalid("constructor parameter type"));
        }
        checker.context.push(expected);
        telescope = body;
        constructor = rest;
    }
    Ok(constructor)
}

pub(super) fn check(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
    theorem: bool,
) -> Checked<()> {
    let mut checker = Checker::new(arena, declarations, &declaration.params)?;
    let expected = checker.lower(declaration.ty, DEPTH)?;
    let level = checker.sort_of(expected, DEPTH)?;
    if theorem && level != 0 {
        return Err(Invalid("expected a proposition"));
    }
    let value = checker.lower(declaration.value, DEPTH)?;
    let actual = checker.infer(value, DEPTH)?;
    checker.require(actual, expected, DEPTH)
}
