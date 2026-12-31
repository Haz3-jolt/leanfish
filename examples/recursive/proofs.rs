pub mod occurrence;
pub mod syntax;

use occurrence::{Failure, FamilyShape, View::*, classify};

#[kani::proof]
#[kani::unwind(3)]
fn strictly_positive_function_fields() {
    let prior: usize = kani::any();
    let parameter: usize = kani::any();
    let levels_match: bool = kani::any();
    let negative: bool = kani::any();
    let recursive_index: bool = kani::any();
    kani::assume(prior <= 8);
    let shape = FamilyShape {
        owner: 1,
        levels: &[],
        parameters: &[None],
        indices: 1,
    };
    let result = classify(6, shape, prior, 64, |id| match id {
        0 => Family(levels_match),
        1 if negative => App(3, 2),
        1 => Var(prior),
        2 => Var(parameter),
        3 => App(0, 2),
        4 if recursive_index => App(3, 2),
        4 => Var(0),
        5 => App(3, 4),
        6 => Pi(1, 5),
        _ => Other,
    });
    let uniform = levels_match && parameter == prior + 1;
    if negative {
        assert!(matches!(result, Err(Failure::Negative)));
    } else if !uniform {
        assert!(matches!(result, Err(Failure::Nonuniform)));
    } else if recursive_index {
        assert!(matches!(result, Err(Failure::RecursiveIndex)));
    } else {
        assert!(matches!(result, Ok(Some(_))));
    }
    kani::cover!(matches!(result, Ok(Some(_))));
    kani::cover!(matches!(result, Err(Failure::Negative)));
    kani::cover!(matches!(result, Err(Failure::RecursiveIndex)));
    kani::cover!(levels_match && parameter == 0 && matches!(result, Err(Failure::Nonuniform)));
}
