use super::*;
use crate::term::model_expr_id as id;

#[kani::proof]
#[kani::unwind(6)]
fn restored_constructor() {
    let [first, second] = kani::any::<[usize; 2]>();
    let [left, right] = kani::any::<[usize; 2]>();
    let depth: usize = kani::any();
    kani::assume(left < right && right < depth && depth <= 12);
    let arena = Arena::model(vec![
        Expr::BVar(0),
        Expr::BVar(first),
        Expr::App {
            function: id(0),
            argument: id(1),
        },
        Expr::BVar(second),
        Expr::App {
            function: id(2),
            argument: id(3),
        },
    ]);
    let result = Terms::new(&arena).restored_prefix(id(4), &[left, right], depth);
    assert_eq!(
        result.is_ok(),
        first == depth - left - 1 && second == depth - right - 1
    );
    if let Ok(prefix) = result {
        assert_eq!(prefix, id(0));
    }
    kani::cover!(result.is_ok() && left == 7 && depth == 10);
    kani::cover!(result.is_err() && first == second);
}

#[kani::proof]
#[kani::unwind(6)]
fn temporary_rollback() {
    let success: bool = kani::any();
    let index: usize = kani::any();
    let mut arena = Arena::model(vec![Expr::BVar(index)]);
    let result = arena.scratch(|arena| {
        let local = arena.temporary(Expr::BVar(0))?;
        arena.temporary(Expr::App {
            function: local,
            argument: id(0),
        })?;
        success.then_some(()).ok_or(MISMATCH)
    });
    assert_eq!(result.is_ok(), success);
    assert!(arena.check_next(1).is_ok());
    assert!(matches!(arena.get(id(0)), Expr::BVar(prior) if *prior == index));
    assert!(arena.resolve(1).is_err());
    kani::cover!(success);
    kani::cover!(!success);
}
