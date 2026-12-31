use super::Declarations;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId, NameId, Theorem};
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
    Const(u32, usize),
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
    context: Vec<Id>,
    store: Store,
}

struct Store {
    nodes: Vec<Node>,
    ids: HashMap<Node, Id>,
    instances: HashMap<Vec<usize>, usize>,
    remaining: usize,
}

impl Store {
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

    fn constant(&mut self, scope: &mut Scope, name: NameId, levels: &[LevelId]) -> Checked<Node> {
        self.remaining = self.remaining.checked_sub(levels.len()).ok_or(LIMIT)?;
        let args = levels
            .iter()
            .map(|&level| scope.sort(level))
            .collect::<Checked<Vec<_>>>()?;
        let next = self.instances.len();
        Ok(Node::Const(
            name.0,
            *self.instances.entry(args).or_insert(next),
        ))
    }

    fn application(
        &self,
        arena: &Arena,
        declarations: &Declarations,
        function: Id,
        argument: Id,
    ) -> Node {
        if let Node::Const(name, _) = self.nodes[function]
            && declarations
                .get(&NameId(name))
                .is_some_and(|decl| decl.is_sort_identity(arena))
        {
            return self.nodes[argument];
        }
        Node::App(function, argument)
    }

    fn lower(
        &mut self,
        arena: &Arena,
        declarations: &Declarations,
        scope: &mut Scope,
        expr: ExprId,
        fuel: usize,
    ) -> Checked<Id> {
        let fuel = self.step(fuel)?;
        let node = match *arena.get(expr) {
            Expr::Sort(level) => Node::Sort(scope.sort(level)?),
            Expr::BVar(index) => Node::Var(index),
            Expr::Const { name, ref levels } => self.constant(scope, name, levels)?,
            Expr::Pi { domain, body } | Expr::Lam { domain, body } => {
                let domain = self.lower(arena, declarations, scope, domain, fuel)?;
                let body = self.lower(arena, declarations, scope, body, fuel)?;
                if matches!(arena.get(expr), Expr::Pi { .. }) {
                    Node::Pi(domain, body)
                } else {
                    Node::Lam(domain, body)
                }
            }
            Expr::App { function, argument } => {
                let function = self.lower(arena, declarations, scope, function, fuel)?;
                let argument = self.lower(arena, declarations, scope, argument, fuel)?;
                self.application(arena, declarations, function, argument)
            }
        };
        Ok(self.intern(node))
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
            context: Vec::new(),
            store: Store {
                nodes: Vec::new(),
                ids: HashMap::new(),
                instances: HashMap::new(),
                remaining: 100_000,
            },
        })
    }

    pub(crate) fn push_type(&mut self, domain: ExprId) -> Checked<usize> {
        let (term, ty) = self.infer(domain, DEPTH)?;
        let sort = self.store.nodes[ty].universe()?;
        self.context.push(term);
        Ok(sort)
    }

    pub(crate) fn ensure_sort(&mut self, expr: ExprId) -> Checked<usize> {
        let (_, ty) = self.infer(expr, DEPTH)?;
        self.store.nodes[ty].universe()
    }

    fn infer(&mut self, expr: ExprId, fuel: usize) -> Checked<(Id, Id)> {
        let fuel = self.store.step(fuel)?;
        let (term, ty) = match *self.arena.get(expr) {
            Expr::Sort(level) => {
                let sort = self.scope.sort(level)?;
                let successor = self.scope.sort_type(level)?;
                (Node::Sort(sort), self.store.intern(Node::Sort(successor)))
            }
            Expr::BVar(index) => {
                let (stored, shift) = binding(&self.context, index)?;
                (
                    Node::Var(index),
                    self.store.rewrite(stored, Edit::Lift(shift), 0, DEPTH)?,
                )
            }
            Expr::Const { name, ref levels } => {
                let decl = self
                    .families
                    .and_then(|group| group.get(&name))
                    .or_else(|| self.declarations.get(&name))
                    .ok_or(Invalid("unknown constant"))?;
                let node = self.store.constant(&mut self.scope, name, levels)?;
                let ty = self.scope.with_arguments(&decl.params, levels, |scope| {
                    self.store
                        .lower(self.arena, self.declarations, scope, decl.ty, DEPTH)
                })?;
                (node, ty)
            }
            ref binder @ (Expr::Pi { domain, body } | Expr::Lam { domain, body }) => {
                let (domain, ty) = self.infer(domain, fuel)?;
                let level = self.store.nodes[ty].universe()?;
                self.context.push(domain);
                let (body, ty) = self.infer(body, fuel)?;
                self.context.pop();
                if matches!(binder, Expr::Pi { .. }) {
                    let sort = self.store.nodes[ty].product_sort(level, |left, right| {
                        self.scope.product_sort(&[left], right)
                    })?;
                    (Node::Pi(domain, body), self.store.intern(sort))
                } else {
                    (
                        Node::Lam(domain, body),
                        self.store.intern(Node::Pi(domain, ty)),
                    )
                }
            }
            Expr::App { function, argument } => {
                let (function, function_ty) = self.infer(function, fuel)?;
                let (argument, ty) = self.infer(argument, fuel)?;
                let (body, edit) = self.store.nodes[function_ty].application(
                    argument,
                    ty,
                    |actual, expected| self.store.mismatch(actual, expected),
                )?;
                let result = self.store.rewrite(body, edit, 0, DEPTH)?;
                (
                    self.store
                        .application(self.arena, self.declarations, function, argument),
                    result,
                )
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
    let (expected, ty) = checker.infer(declaration.ty, DEPTH)?;
    let level = checker.store.nodes[ty].universe()?;
    if theorem && level != 0 {
        return Err(Invalid("expected a proposition"));
    }
    let (_, actual) = checker.infer(declaration.value, DEPTH)?;
    if actual != expected {
        return Err(checker.store.mismatch(actual, expected));
    }
    Ok(())
}
