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
pub(super) const APPLICATION: CheckError = Unsupported("application in a type");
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
    Const(ExprId),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
}

impl Node {
    fn universe(self) -> Checked<usize> {
        match self {
            Self::Sort(level) => Ok(level),
            Self::App(..) | Self::Const(_) => Err(CONVERSION),
            _ => Err(Invalid("expected a type")),
        }
    }

    fn bind_domain(self, domain: Id, context: &mut Vec<Id>) -> Checked<usize> {
        let level = self.universe()?;
        context.push(domain);
        Ok(level)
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
            Self::App(..) | Self::Const(_) => Err(CONVERSION),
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
            Self::Sort(_) | Self::Var(_) | Self::Const(_) => self,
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
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    context: Vec<Id>,
    remaining: usize,
}

impl Checker<'_> {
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
            Node::Sort(_) | Node::Const(_) => return Ok(id),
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

    fn mismatch(&self, mut actual: Id, mut expected: Id) -> CheckError {
        loop {
            match (self.nodes[actual], self.nodes[expected]) {
                (Node::App(..) | Node::Const(_), _) | (_, Node::App(..) | Node::Const(_)) => {
                    return CONVERSION;
                }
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

    fn signature(&mut self, expr: ExprId, scope: &mut Scope, fuel: usize) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match *self.arena.get(expr) {
            Expr::Sort(level) => Node::Sort(scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Pi { domain, body } => Node::Pi(
                self.signature(domain, scope, fuel)?,
                self.signature(body, scope, fuel)?,
            ),
            _ => return Err(Unsupported("complex applied constant signature")),
        };
        Ok(self.intern(node))
    }

    fn function(&mut self, expr: ExprId, scope: &mut Scope, fuel: usize) -> Checked<(Id, Id)> {
        let Expr::Const { name, levels } = self.arena.get(expr) else {
            return self.infer(expr, scope, fuel);
        };
        let fuel = self.step(fuel)?;
        let ty = with_constant(self.declarations, *name, levels, scope, |decl, instance| {
            if decl.recursor.is_some() {
                return Err(Unsupported("recursor in scoped product"));
            }
            self.signature(decl.ty, instance, fuel)
        })?;
        Ok((self.intern(Node::Const(expr)), ty))
    }

    fn infer(&mut self, expr: ExprId, scope: &mut Scope, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.step(fuel)?;
        let (term, ty) = match *self.arena.get(expr) {
            Expr::Sort(level) => {
                let sort = scope.sort(level)?;
                let successor = scope.sort_type(level)?;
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
                return with_constant(self.declarations, name, levels, scope, |_, _| {
                    Err(Unsupported("constant in scoped product"))
                });
            }
            ref binder @ (Expr::Pi { domain, body } | Expr::Lam { domain, body }) => {
                let (domain, ty) = self.infer(domain, scope, fuel)?;
                let level = self.nodes[ty].bind_domain(domain, &mut self.context)?;
                let (body, ty) = self.infer(body, scope, fuel)?;
                self.context.pop();
                if matches!(binder, Expr::Pi { .. }) {
                    let sort = self.nodes[ty]
                        .product_sort(level, |left, right| scope.product_sort(&[left], right))?;
                    (Node::Pi(domain, body), self.intern(sort))
                } else {
                    (Node::Lam(domain, body), self.intern(Node::Pi(domain, ty)))
                }
            }
            Expr::App { function, argument } => {
                let (function, function_ty) = self.function(function, scope, fuel)?;
                let (argument, ty) = self.infer(argument, scope, fuel)?;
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
    let mut scope = Scope::new(&arena.levels, &declaration.params)?;
    let mut checker = Checker {
        arena,
        declarations,
        nodes: Vec::new(),
        ids: HashMap::new(),
        context: Vec::new(),
        remaining: 100_000,
    };
    let (expected, ty) = checker.infer(declaration.ty, &mut scope, DEPTH)?;
    let level = checker.nodes[ty].universe()?;
    if theorem && level != 0 {
        return Err(Invalid("expected a proposition"));
    }
    let (_, actual) = checker.infer(declaration.value, &mut scope, DEPTH)?;
    if actual != expected {
        return Err(checker.mismatch(actual, expected));
    }
    Ok(())
}
