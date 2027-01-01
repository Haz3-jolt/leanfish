use super::{Declarations, with_constant};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, NameId, Theorem};
use std::collections::HashMap;

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub(super) const DOMAIN: CheckError = Unsupported("product as a binder domain");
pub(super) const NAT: CheckError = Unsupported("natural in simple judgment");
const LIMIT: CheckError = Unsupported("scoped product limit");
const CONVERSION: CheckError = Unsupported("product requires conversion");
const DEPTH: usize = 128;

type Id = usize;
type Checked<T> = Result<T, CheckError>;

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Node {
    Nat(ExprId),
    Const(NameId),
    Sort(usize),
    Var(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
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
        compare: impl FnOnce(Id, Id) -> Checked<()>,
    ) -> Checked<(Id, Edit)> {
        match self {
            Self::Pi(domain, body) => {
                compare(actual, domain)?;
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
            Self::Sort(_) | Self::Var(_) | Self::Nat(_) | Self::Const(_) => self,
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
    remaining: usize,
}

impl<'a> Checker<'a> {
    fn intern(&mut self, node: Node) -> Id {
        *self.ids.entry(node).or_insert_with(|| {
            let id = self.nodes.len();
            self.nodes.push(node);
            id
        })
    }

    fn step(&mut self, fuel: usize) -> Checked<usize> {
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        fuel.checked_sub(1).ok_or(LIMIT)
    }

    fn rewrite(&mut self, id: Id, edit: Edit, depth: usize, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match self.nodes[id] {
            Node::Sort(_) | Node::Const(_) | Node::Nat(_) => return Ok(id),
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

    fn numeral(&mut self, mut id: Id) -> Checked<Option<(&'a [u8], usize)>> {
        let Some(nat) = &self.arena.nat else {
            return Ok(None);
        };
        let [_, zero, succ] = nat.constants();
        let mut successors = 0;
        loop {
            match self.nodes[id] {
                Node::Nat(expr) => {
                    let Expr::Nat(value) = self.arena.get(expr) else {
                        return Err(CONVERSION);
                    };
                    self.remaining = self
                        .remaining
                        .checked_sub(value.digits().len() / 64)
                        .ok_or(LIMIT)?;
                    return Ok(Some((value.digits(), successors)));
                }
                Node::Const(name) if name == zero => return Ok(Some((b"0", successors))),
                Node::App(function, argument) if self.nodes[function] == Node::Const(succ) => {
                    self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
                    successors += 1;
                    id = argument;
                }
                _ => return Ok(None),
            }
        }
    }

    fn compare(&mut self, actual: Id, expected: Id, fuel: usize) -> Checked<()> {
        if actual == expected {
            return Ok(());
        }
        let fuel = self.step(fuel)?;
        match (self.nodes[actual], self.nodes[expected]) {
            (Node::Pi(left, body), Node::Pi(right, other)) => {
                self.compare(left, right, fuel)?;
                self.compare(body, other, fuel)
            }
            (Node::App(left, arg), Node::App(right, other)) => {
                if left != right {
                    if !matches!(
                        (self.nodes[left], self.nodes[right]),
                        (Node::App(..), Node::App(..))
                    ) {
                        return Err(CONVERSION);
                    }
                    self.compare(left, right, fuel)?;
                }
                if arg == other {
                    return Ok(());
                }
                if let (Some((first, steps)), Some((second, more))) =
                    (self.numeral(arg)?, self.numeral(other)?)
                {
                    let equal = if steps >= more {
                        crate::natural::plus_equals(first, steps - more, second)
                    } else {
                        crate::natural::plus_equals(second, more - steps, first)
                    };
                    if equal {
                        return Ok(());
                    }
                    if matches!(self.nodes[left], Node::Var(_)) {
                        return Err(Invalid("unequal natural indices"));
                    }
                }
                Err(CONVERSION)
            }
            (Node::App(..), _) | (_, Node::App(..)) => Err(CONVERSION),
            _ => Err(Invalid("product type mismatch")),
        }
    }

    fn infer(&mut self, expr: ExprId, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.step(fuel)?;
        let (term, ty) = match *self.arena.get(expr) {
            Expr::Nat(ref value) => {
                let name = value.infer(self.arena.nat.as_ref())?;
                (Node::Nat(expr), self.intern(Node::Const(name)))
            }
            Expr::Sort(level) => {
                let sort = self.scope.sort(level)?;
                let successor = self.scope.sort_type(level)?;
                (Node::Sort(sort), self.intern(Node::Sort(successor)))
            }
            Expr::BVar(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                (
                    Node::Var(index),
                    self.rewrite(stored, Edit::Lift(shift), 0, DEPTH)?,
                )
            }
            Expr::Const { name, ref levels } => {
                let ty =
                    with_constant(self.declarations, name, levels, &mut self.scope, |ty, _| {
                        Ok(ty)
                    })?;
                if !self
                    .arena
                    .nat
                    .as_ref()
                    .is_some_and(|nat| nat.constants().contains(&name))
                {
                    return Err(Unsupported("constant in scoped product"));
                }
                (Node::Const(name), self.infer(ty, fuel)?.0)
            }
            ref binder @ (Expr::Pi { domain, body } | Expr::Lam { domain, body }) => {
                let (domain, ty) = self.infer(domain, fuel)?;
                let level = self.nodes[ty].universe()?;
                self.context.push(domain);
                let (body, ty) = self.infer(body, fuel)?;
                self.context.pop();
                if matches!(binder, Expr::Pi { .. }) {
                    let sort = self.nodes[ty].product_sort(level, |left, right| {
                        self.scope.product_sort(&[left], right)
                    })?;
                    (Node::Pi(domain, body), self.intern(sort))
                } else {
                    (Node::Lam(domain, body), self.intern(Node::Pi(domain, ty)))
                }
            }
            Expr::App { function, argument } => {
                let (function, function_ty) = self.infer(function, fuel)?;
                let (argument, ty) = self.infer(argument, fuel)?;
                let (body, edit) =
                    self.nodes[function_ty].application(argument, ty, |actual, expected| {
                        self.compare(actual, expected, DEPTH)
                    })?;
                let result = self.rewrite(body, edit, 0, DEPTH)?;
                (Node::App(function, argument), result)
            }
        };
        Ok((self.intern(term), ty))
    }
}

pub(super) fn check(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
    theorem: bool,
) -> Checked<()> {
    let mut checker = Checker {
        arena,
        declarations,
        scope: Scope::new(&arena.levels, &declaration.params)?,
        nodes: Vec::new(),
        ids: HashMap::new(),
        context: Vec::new(),
        remaining: 100_000,
    };
    let (expected, ty) = checker.infer(declaration.ty, DEPTH)?;
    let level = checker.nodes[ty].universe()?;
    if theorem && level != 0 {
        return Err(Invalid("expected a proposition"));
    }
    let (_, actual) = checker.infer(declaration.value, DEPTH)?;
    checker.compare(actual, expected, DEPTH)
}
