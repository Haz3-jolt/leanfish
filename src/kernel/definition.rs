use super::{Declarations, Lets, Simple, check_simple_domain, infer, type_head, type_universe};
use crate::CheckError::{self, Invalid};
use crate::context::{BinderType, LocalContext};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, Theorem};
use std::borrow::Cow;

pub(super) fn check_definition(
    arena: &Arena,
    declaration: &Theorem,
    simple: &mut Simple,
) -> Result<(), CheckError> {
    let mut scope = Scope::new(&arena.levels, &declaration.params)?;
    if super::enumeration::forwards(arena, declaration, simple.declarations) {
        return Ok(());
    }
    let declared = signature(arena, declaration.ty, &mut scope, simple)?;
    let inferred = infer::<true>(
        arena,
        declaration.value,
        LocalContext::new(),
        &mut scope,
        simple,
    )?;
    compare(&declared, &inferred)
}

pub(super) fn signature(
    arena: &Arena,
    ty: ExprId,
    scope: &mut Scope,
    simple: &mut Simple,
) -> Result<LocalContext, CheckError> {
    let mut declared = LocalContext::new();
    let mut lets = Lets::default();
    let mut ty = lets.head(arena, ty, &declared, scope)?;
    while let Expr::Pi { domain, body } = *ty {
        let binder = simple.binder(arena, &mut declared, domain, scope, &mut lets)?;
        declared.push(binder);
        ty = lets.head(arena, body, &declared, scope)?;
    }
    let result = type_head(arena, &ty, scope, simple.declarations)?;
    declared.push(check_simple_domain(&declared, result, |id| scope.sort(id))?);
    Ok(declared)
}

fn compare(declared: &[BinderType], inferred: &[BinderType]) -> Result<(), CheckError> {
    if declared.is_empty() || declared.iter().rev().ne(inferred) {
        return Err(Invalid("definition type mismatch"));
    }
    Ok(())
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn complete_signature() {
    let declared: [BinderType; 5] = kani::any();
    let inferred: [BinderType; 5] = kani::any();
    let count: usize = kani::any();
    let length: usize = kani::any();
    kani::assume(count <= declared.len() && length <= inferred.len());
    let accepted = compare(&declared[..count], &inferred[..length]).is_ok();
    let mut expected = count > 0 && count == length;
    for position in 0..count {
        expected &= declared[position] == inferred[count - position - 1];
    }
    assert_eq!(accepted, expected);
    kani::cover!(accepted && count == 5 && matches!(declared[4], BinderType::Var(_)));
    kani::cover!(!accepted && count == 2 && length == 2 && declared[1] == inferred[0]);
    kani::cover!(!accepted && count == 1 && length == 2 && declared[0] == inferred[0]);
}

pub(super) fn product_sort<'a>(
    arena: &'a Arena,
    mut ty: Cow<'a, Expr>,
    context: &mut LocalContext,
    lets: &mut Lets,
    scope: &mut Scope,
    declarations: &Declarations,
) -> Result<usize, CheckError> {
    let prefix = context.len();
    let saved = lets.len();
    let mut domains = Vec::new();
    loop {
        let (component, next) = match *ty {
            Expr::Pi { domain, body } => {
                (lets.domain_head(arena, domain, context, scope)?, Some(body))
            }
            _ => (ty, None),
        };
        let component = type_head(arena, &component, scope, declarations)?;
        let entry = check_simple_domain(context, component, |id| scope.sort(id))?;
        let universe = match *component {
            Expr::Sort(level) => scope.sort_type(level)?,
            Expr::BVar(index) => type_universe(context, index)?,
            _ => return Err(CheckError::Unsupported("complex product component")),
        };
        let Some(body) = next else {
            context.truncate(prefix);
            lets.truncate(saved);
            return scope.product_sort(&domains, universe);
        };
        domains.push(universe);
        context.push(entry);
        ty = lets.head(arena, body, context, scope)?;
    }
}
