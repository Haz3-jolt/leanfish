use super::{check_simple_domain, infer_variable};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::BinderType;
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId};
use std::borrow::Cow;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Atom {
    Sort(LevelId),
    BVar(usize),
}

#[derive(Default)]
pub(super) struct Lets(Vec<(usize, Atom)>);

impl Lets {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn truncate(&mut self, saved: usize) {
        self.0.truncate(saved);
    }

    fn resolve<'a>(&self, depth: usize, expr: &'a Expr) -> Result<Cow<'a, Expr>, CheckError> {
        let Expr::BVar(index) = *expr else {
            return Ok(Cow::Borrowed(expr));
        };
        Ok(Cow::Owned(match substitute(&self.0, depth, index)? {
            Atom::Sort(level) => Expr::Sort(level),
            Atom::BVar(index) => Expr::BVar(index),
        }))
    }

    pub(super) fn domain_head<'a>(
        &mut self,
        arena: &'a Arena,
        id: ExprId,
        context: &[BinderType],
        scope: &mut Scope,
    ) -> Result<Cow<'a, Expr>, CheckError> {
        let saved = self.len();
        let expr = self.head(arena, id, context, scope);
        self.truncate(saved);
        expr
    }

    pub(super) fn head<'a>(
        &mut self,
        arena: &'a Arena,
        mut id: ExprId,
        context: &[BinderType],
        scope: &mut Scope,
    ) -> Result<Cow<'a, Expr>, CheckError> {
        let depth = context.len();
        while let Expr::Let { ty, value, body } = *arena.get(id) {
            let annotation = self.resolve(depth, arena.get(ty))?;
            let declared = check_simple_domain(context, &annotation, |level| scope.sort(level))?;
            let value = match *self.resolve(depth, arena.get(value))? {
                Expr::Sort(level) => Atom::Sort(level),
                Expr::BVar(index) => Atom::BVar(index),
                _ => return Err(Unsupported("complex let value")),
            };
            self.0
                .push(checked_binding(context, declared, value, |level| {
                    scope.sort_type(level)
                })?);
            id = body;
        }
        self.resolve(depth, arena.get(id))
    }
}

fn checked_binding(
    context: &[BinderType],
    declared: BinderType,
    value: Atom,
    sort_type: impl FnOnce(LevelId) -> Result<usize, CheckError>,
) -> Result<(usize, Atom), CheckError> {
    let inferred = match value {
        Atom::Sort(level) => BinderType::Sort(sort_type(level)?),
        Atom::BVar(index) => infer_variable(context, index)?,
    };
    if inferred != declared {
        return Err(Invalid("let value type mismatch"));
    }
    Ok((context.len(), value))
}

fn substitute(
    bindings: &[(usize, Atom)],
    depth: usize,
    mut index: usize,
) -> Result<Atom, CheckError> {
    for &(outer, value) in bindings.iter().rev() {
        let inner = depth - outer;
        if index < inner {
            break;
        }
        if index == inner {
            return match value {
                Atom::BVar(stored) => Ok(Atom::BVar(
                    stored
                        .checked_add(inner)
                        .ok_or(Unsupported("let lift overflow"))?,
                )),
                Atom::Sort(_) => Ok(value),
            };
        }
        index -= 1;
    }
    Ok(Atom::BVar(index))
}

#[cfg(kani)]
#[kani::proof]
fn binding_requires_matching_type() {
    let entries: [BinderType; 8] = kani::any();
    let depth: usize = kani::any();
    kani::assume(depth <= entries.len());
    let context = &entries[..depth];
    let declared: BinderType = kani::any();
    let successor: Option<usize> = kani::any();
    let index: usize = kani::any();
    let (value, expected) = if kani::any() {
        (Atom::Sort(LevelId::ZERO), successor.map(BinderType::Sort))
    } else {
        (Atom::BVar(index), crate::context::lookup(context, index))
    };
    let result = checked_binding(context, declared, value, |_| {
        successor.ok_or(Invalid("unbound level"))
    });
    kani::cover!(result.is_ok() && matches!(value, Atom::Sort(_)));
    kani::cover!(result.is_ok() && matches!(declared, BinderType::Var(_)) && depth == 8);
    kani::cover!(result.is_err() && expected.is_some());
    kani::cover!(result.is_err() && expected.is_none());
    assert_eq!(
        result.ok(),
        (expected == Some(declared)).then_some((depth, value))
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn nested_zeta() {
    fn atom() -> Atom {
        if kani::any() {
            Atom::Sort(LevelId::ZERO)
        } else {
            Atom::BVar(kani::any())
        }
    }

    let outer: usize = kani::any();
    let inner: usize = kani::any();
    let depth: usize = kani::any();
    kani::assume(outer <= inner && inner <= depth);
    let bindings = [(outer, atom()), (inner, atom())];
    let index: usize = kani::any();
    let result = substitute(&bindings, depth, index);
    let newest = (depth - inner) as u128;
    let oldest = (depth - outer) as u128 + 1;
    let position = index as u128;
    let expected = if position == newest || position == oldest {
        let (at, value) = bindings[usize::from(position == newest)];
        match value {
            Atom::BVar(stored) => usize::try_from(stored as u128 + (depth - at) as u128)
                .ok()
                .map(Atom::BVar),
            Atom::Sort(_) => Some(value),
        }
    } else {
        let skipped = usize::from(position > newest) + usize::from(position > oldest);
        Some(Atom::BVar(index - skipped))
    };
    kani::cover!(position == oldest && matches!(expected, Some(Atom::Sort(_))));
    kani::cover!(position == newest && newest > 0 && matches!(expected, Some(Atom::BVar(_))));
    kani::cover!(position > oldest);
    kani::cover!(expected.is_none());
    assert_eq!(result.ok(), expected);
}
