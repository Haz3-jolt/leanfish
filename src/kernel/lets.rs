use super::{check_domain, infer_variable};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::BinderType;
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId};

#[derive(Default)]
pub(super) struct Lets(Vec<(usize, Expr)>);

impl Lets {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn truncate(&mut self, saved: usize) {
        self.0.truncate(saved);
    }

    pub(super) fn domain(
        &mut self,
        arena: &Arena,
        id: ExprId,
        context: &[BinderType],
        scope: &mut Scope,
    ) -> Result<BinderType, CheckError> {
        let expr = self.domain_head(arena, id, context, scope)?;
        check_domain(context, &expr, |level| scope.sort(level))
    }

    pub(super) fn domain_head(
        &mut self,
        arena: &Arena,
        id: ExprId,
        context: &[BinderType],
        scope: &mut Scope,
    ) -> Result<Expr, CheckError> {
        let saved = self.len();
        let expr = self.head(arena, id, context, scope);
        self.truncate(saved);
        expr
    }

    pub(super) fn head(
        &mut self,
        arena: &Arena,
        mut id: ExprId,
        context: &[BinderType],
        scope: &mut Scope,
    ) -> Result<Expr, CheckError> {
        let depth = context.len();
        while let Expr::Let { ty, value, body } = *arena.get(id) {
            let annotation = substitute(&self.0, depth, *arena.get(ty))?;
            let declared = check_domain(context, &annotation, |level| scope.sort(level))?;
            let value = substitute(&self.0, depth, *arena.get(value))?;
            self.0
                .push(checked_binding(context, declared, value, |level| {
                    scope.sort_type(level)
                })?);
            id = body;
        }
        substitute(&self.0, depth, *arena.get(id))
    }
}

fn checked_binding(
    context: &[BinderType],
    declared: BinderType,
    value: Expr,
    sort_type: impl FnOnce(LevelId) -> Result<usize, CheckError>,
) -> Result<(usize, Expr), CheckError> {
    let inferred = match value {
        Expr::Sort(level) => BinderType::Sort(sort_type(level)?),
        Expr::BVar(index) => infer_variable(context, index)?,
        _ => return Err(Unsupported("complex let value")),
    };
    if inferred != declared {
        return Err(Invalid("let value type mismatch"));
    }
    Ok((context.len(), value))
}

fn substitute(bindings: &[(usize, Expr)], depth: usize, expr: Expr) -> Result<Expr, CheckError> {
    let Expr::BVar(mut index) = expr else {
        return Ok(expr);
    };
    for &(outer, value) in bindings.iter().rev() {
        let inner = depth - outer;
        if index < inner {
            break;
        }
        if index == inner {
            return match value {
                Expr::BVar(stored) => Ok(Expr::BVar(
                    stored
                        .checked_add(inner)
                        .ok_or(Unsupported("let lift overflow"))?,
                )),
                _ => Ok(value),
            };
        }
        index -= 1;
    }
    Ok(Expr::BVar(index))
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
        (Expr::Sort(LevelId::ZERO), successor.map(BinderType::Sort))
    } else {
        (Expr::BVar(index), crate::context::lookup(context, index))
    };
    let result = checked_binding(context, declared, value, |_| {
        successor.ok_or(Invalid("unbound level"))
    });
    kani::cover!(result.is_ok() && matches!(value, Expr::Sort(_)));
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
    fn atom() -> Expr {
        if kani::any() {
            Expr::Sort(LevelId::ZERO)
        } else {
            Expr::BVar(kani::any())
        }
    }

    let outer: usize = kani::any();
    let inner: usize = kani::any();
    let depth: usize = kani::any();
    kani::assume(outer <= inner && inner <= depth);
    let bindings = [(outer, atom()), (inner, atom())];
    let index: usize = kani::any();
    let result = substitute(&bindings, depth, Expr::BVar(index));
    let newest = (depth - inner) as u128;
    let oldest = (depth - outer) as u128 + 1;
    let position = index as u128;
    let expected = if position == newest || position == oldest {
        let (at, value) = bindings[usize::from(position == newest)];
        match value {
            Expr::BVar(stored) => usize::try_from(stored as u128 + (depth - at) as u128)
                .ok()
                .map(Expr::BVar),
            _ => Some(value),
        }
    } else {
        let skipped = usize::from(position > newest) + usize::from(position > oldest);
        Some(Expr::BVar(index - skipped))
    };
    kani::cover!(position == oldest && matches!(expected, Some(Expr::Sort(_))));
    kani::cover!(position == newest && newest > 0 && matches!(expected, Some(Expr::BVar(_))));
    kani::cover!(position > oldest);
    kani::cover!(expected.is_none());
    assert_eq!(result.ok(), expected);
}
