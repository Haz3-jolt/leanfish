use crate::context::BinderType::{self, Var};

fn result_type(
    parameter: usize,
    motive_body: usize,
    minor: &[BinderType],
    field: &[BinderType],
) -> Option<BinderType> {
    let result = motive_body.checked_sub(1)?;
    (minor == [Var(motive_body), Var(parameter)] && field == [Var(parameter)])
        .then_some(Var(result))
}

pub(super) fn eliminate<'a>(
    arena: &'a crate::term::Arena,
    context: &[BinderType],
    scope: &mut crate::level::Scope<'a>,
    simple: &mut super::Simple<'a>,
    recursor: &crate::term::StructureRecursor,
    levels: &[crate::level::LevelId],
    [parameter, motive, minor, major]: [crate::term::ExprId; 4],
) -> Result<BinderType, crate::CheckError> {
    use super::{infer, type_universe};
    use crate::CheckError::{Invalid, Unsupported};
    use crate::level::LevelId;
    use crate::term::Expr;

    if recursor.field_arity != 0 {
        return Err(Unsupported("function field elimination"));
    }
    let Some((&target, arguments)) = levels.split_first() else {
        return Err(Invalid("missing elimination level"));
    };
    let universe = arguments.first().copied().unwrap_or(LevelId::ZERO);
    let Expr::BVar(input) = *arena.get(parameter) else {
        return Err(Unsupported("computed structure parameter"));
    };
    if type_universe(context, input)? != scope.sort_type(universe)? {
        return Err(Invalid("product type mismatch"));
    }
    let check_instance = |id, expected| {
        let Expr::App { function, argument } = *arena.get(id) else {
            return Err(Unsupported("structure instance"));
        };
        let Expr::Const { name, levels } = arena.get(function) else {
            return Err(Unsupported("structure head"));
        };
        if *name != expected || &**levels != arguments || arena.get(argument) != &Expr::BVar(input)
        {
            return Err(Unsupported("different structure instance"));
        }
        Ok(())
    };
    let Expr::Lam { domain, body } = *arena.get(motive) else {
        return Err(Unsupported("structure motive"));
    };
    check_instance(domain, recursor.family)?;
    let Expr::BVar(output) = *arena.get(body) else {
        return Err(Unsupported("non-variable motive result"));
    };
    let outer = output
        .checked_sub(1)
        .ok_or(Invalid("product type mismatch"))?;
    if type_universe(context, outer)? != scope.sort(target)? {
        return Err(Invalid("product type mismatch"));
    }
    let Expr::App { function, argument } = *arena.get(major) else {
        return Err(Unsupported("structure major"));
    };
    check_instance(function, recursor.constructor)?;
    let mut local = context.to_vec();
    let minor = infer::<false>(arena, minor, &mut local, scope, simple)?;
    let field = infer::<false>(arena, argument, &mut local, scope, simple)?;
    result_type(input, output, &minor.ty, &field.ty).ok_or(Invalid("product type mismatch"))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn structure_application() {
    let parameter: usize = kani::any();
    let output: usize = kani::any();
    let minor: [BinderType; 3] = kani::any();
    let field: [BinderType; 2] = kani::any();
    let branches: usize = kani::any();
    let fields: usize = kani::any();
    kani::assume(branches <= 3 && fields <= 2);
    let result = result_type(parameter, output, &minor[..branches], &field[..fields]);
    let expected = branches == 2
        && fields == 1
        && field[0] == Var(parameter)
        && minor[1] == Var(parameter)
        && minor[0] == Var(output)
        && output > 0;
    assert_eq!(
        result,
        if expected {
            Some(Var(output - 1))
        } else {
            None
        }
    );
    kani::cover!(expected && parameter != output - 1);
    kani::cover!(!expected && branches == 2 && fields == 1);
}
