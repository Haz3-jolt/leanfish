use super::{Declarations, with_constant};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, Theorem};
use std::collections::HashMap;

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
}

impl Node {
    fn loose_bound(self, bound: impl Fn(Id) -> u8) -> u8 {
        match self {
            Self::Sort(_) => 0,
            Self::Var(index) => u8::try_from(index.saturating_add(1)).unwrap_or(u8::MAX),
            Self::Pi(domain, body) | Self::Lam(domain, body) => {
                let body = match bound(body) {
                    u8::MAX => u8::MAX,
                    loose => loose.saturating_sub(1),
                };
                bound(domain).max(body)
            }
            Self::App(function, argument) => bound(function).max(bound(argument)),
        }
    }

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
        mismatch: impl FnOnce(Id, Id) -> CheckError,
    ) -> Checked<(Id, Edit)> {
        match self {
            Self::Pi(domain, body) if domain == actual => Ok((body, Edit::Substitute(argument))),
            Self::Pi(domain, _) => Err(mismatch(actual, domain)),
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
            Self::Sort(_) | Self::Var(_) => self,
        })
    }
}

fn binding(context: &[Id], index: usize) -> Checked<(Id, usize)> {
    const UNBOUND: CheckError = Invalid("unbound variable");
    let shift = index.checked_add(1).ok_or(UNBOUND)?;
    let position = context.len().checked_sub(shift).ok_or(UNBOUND)?;
    Ok((context[position], shift))
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Edit {
    Lift(usize),
    Substitute(Id),
}

impl Edit {
    fn root_key(self, id: Id, depth: usize, fuel: usize) -> Option<(Id, Self)> {
        (depth == 0 && fuel == DEPTH).then_some((id, self))
    }

    fn unaffected(self, bound: u8, depth: usize) -> bool {
        self == Self::Lift(0) || (bound != u8::MAX && usize::from(bound) <= depth)
    }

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
    loose: Vec<u8>,
    ids: HashMap<Node, Id>,
    rewrites: HashMap<(Id, Edit), Id>,
    context: Vec<Id>,
    remaining: usize,
}

impl Checker<'_> {
    fn intern(&mut self, node: Node) -> Id {
        *self.ids.entry(node).or_insert_with(|| {
            let id = self.nodes.len();
            self.loose.push(node.loose_bound(|child| self.loose[child]));
            self.nodes.push(node);
            id
        })
    }

    fn step(&mut self, fuel: usize) -> Checked<usize> {
        self.remaining = self.remaining.checked_sub(1).ok_or(LIMIT)?;
        fuel.checked_sub(1).ok_or(LIMIT)
    }

    fn rewrite(&mut self, id: Id, edit: Edit, depth: usize, fuel: usize) -> Checked<Id> {
        let next = self.step(fuel)?;
        if edit.unaffected(self.loose[id], depth) {
            return Ok(id);
        }
        if let Node::Var(index) = self.nodes[id] {
            let node = edit.variable(index, depth, |argument, shift| {
                let lifted = self.rewrite(argument, Edit::Lift(shift), 0, next)?;
                Ok(self.nodes[lifted])
            })?;
            return Ok(self.intern(node));
        }
        let key = edit.root_key(id, depth, fuel);
        if let Some(key) = key
            && let Some(&result) = self.rewrites.get(&key)
        {
            return Ok(result);
        }
        let node = self.nodes[id].map_children(depth, |child, cutoff| {
            self.rewrite(child, edit, cutoff, next)
        })?;
        let result = self.intern(node);
        if let Some(key) = key {
            self.rewrites.insert(key, result);
        }
        Ok(result)
    }

    fn mismatch(&self, mut actual: Id, mut expected: Id) -> CheckError {
        loop {
            match (self.nodes[actual], self.nodes[expected]) {
                (Node::App(..), _) | (_, Node::App(..)) => return CONVERSION,
                (Node::Pi(left, body), Node::Pi(right, other)) => {
                    (actual, expected) = if left != right {
                        (left, right)
                    } else {
                        (body, other)
                    };
                }
                _ => return Invalid("product type mismatch"),
            }
        }
    }

    fn infer(&mut self, expr: ExprId, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.step(fuel)?;
        let (term, ty) = match *self.arena.get(expr) {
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
                return with_constant(self.declarations, name, levels, &mut self.scope, |_, _| {
                    Err(Unsupported("constant in scoped product"))
                });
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
                        self.mismatch(actual, expected)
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
        loose: Vec::new(),
        ids: HashMap::new(),
        rewrites: HashMap::new(),
        context: Vec::new(),
        remaining: 100_000,
    };
    let (expected, ty) = checker.infer(declaration.ty, DEPTH)?;
    let level = checker.nodes[ty].universe()?;
    if theorem && level != 0 {
        return Err(Invalid("expected a proposition"));
    }
    let (_, actual) = checker.infer(declaration.value, DEPTH)?;
    if actual != expected {
        return Err(checker.mismatch(actual, expected));
    }
    Ok(())
}
