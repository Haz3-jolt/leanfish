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
