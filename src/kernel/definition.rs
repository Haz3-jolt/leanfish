use super::{check_domain, infer, type_universe};
use crate::CheckError::{self, Invalid};
use crate::context::{BinderType, LocalContext};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, Theorem};

pub fn check_definition(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &crate::Declarations,
) -> Result<(), CheckError> {
    let mut scope = Scope::new(&arena.levels, &declaration.params)?;
    let mut declared = LocalContext::new();
    let mut ty = declaration.ty;
    while let Expr::Pi { domain, body } = *arena.get(ty) {
        let expr = arena.get(domain);
        declared.push(check_domain(&declared, expr, |id| scope.sort(id))?);
        ty = body;
    }
    declared.push(check_domain(&declared, arena.get(ty), |id| scope.sort(id))?);
    let inferred = infer::<true>(
        arena,
        declaration.value,
        LocalContext::new(),
        &mut scope,
        Some(declarations),
    )?;
    compare(&declared, &inferred)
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

pub(super) fn product_sort(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope,
) -> Result<usize, CheckError> {
    let prefix = context.len();
    let mut domains = Vec::new();
    loop {
        let (component, next) = match *arena.get(ty) {
            Expr::Pi { domain, body } => (arena.get(domain), Some(body)),
            _ => (arena.get(ty), None),
        };
        let entry = check_domain(context, component, |id| scope.sort(id))?;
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
