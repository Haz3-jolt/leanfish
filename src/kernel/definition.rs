use super::{Simple, check_domain, check_simple_domain, infer, type_universe};
use crate::CheckError::{self, Invalid};
use crate::context::{BinderType, LocalContext};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, Theorem};

pub(super) fn check_definition<'a>(
    arena: &'a Arena,
    declaration: &Theorem,
    simple: &mut Simple<'a>,
) -> Result<(), CheckError> {
    let mut scope = Scope::new(&arena.levels, &declaration.params)?;
    if super::enumeration::forwards(arena, declaration, simple.declarations) {
        return Ok(());
    }
    let declared = signature(arena, declaration.ty, &mut scope, simple)?;
    let inferred = infer::<true>(
        arena,
        declaration.value,
        &mut LocalContext::new(),
        &mut scope,
        simple,
    )?;
    compare(&declared, &inferred.ty)
}

pub(super) fn signature(
    arena: &Arena,
    mut ty: ExprId,
    scope: &mut Scope,
    simple: &mut Simple,
) -> Result<LocalContext, CheckError> {
    let mut declared = LocalContext::new();
    while let Expr::Pi { domain, body } = *arena.get(ty) {
        let binder = simple.binder(arena, &mut declared, domain, scope)?;
        declared.push(binder);
        ty = body;
    }
    let result = check_domain(arena, &mut declared, ty, scope, simple.declarations)?;
    declared.push(result);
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
#[kani::solver(minisat)]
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

pub(super) fn product_sort(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope,
    declarations: &super::Declarations,
) -> Result<usize, CheckError> {
    let prefix = context.len();
    let mut domains = Vec::new();
    loop {
        let (component, next) = match *arena.get(ty) {
            Expr::Pi { domain, body } => (domain, Some(body)),
            _ => (ty, None),
        };
        let component = super::type_head(arena, component, scope, declarations)?;
        let entry = check_simple_domain(context, component, |id| scope.sort(id))?;
        let universe = match *component {
            Expr::Sort(level) => scope.sort_type(level)?,
            Expr::BVar(index) => type_universe(context, index)?,
            _ => return Err(CheckError::Unsupported("complex product component")),
        };
        let Some(body) = next else {
            context.truncate(prefix);
            return scope.product_sort(&domains, universe);
        };
        domains.push(universe);
        context.push(entry);
        ty = body;
    }
}
