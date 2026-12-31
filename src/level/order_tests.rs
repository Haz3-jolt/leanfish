use super::tests::{PARAMS, evaluate};
use super::*;
use Level::{IMax, Max, Param, Succ};

const ZERO: LevelId = LevelId::ZERO;
const FIRST: LevelId = LevelId(1);
const SECOND: LevelId = LevelId(2);

fn push(levels: &mut Levels, node: Level) -> LevelId {
    levels.push(levels.0.len() as u32 + 1, node).unwrap()
}

#[test]
fn imax_le_max() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    let positive = push(&mut levels, Succ(SECOND));
    for right in [SECOND, ZERO, positive] {
        let guarded = push(&mut levels, IMax(FIRST, right));
        let maximum = push(&mut levels, Max(FIRST, right));
        let mut scope = Scope::new(&levels, &PARAMS).unwrap();
        assert_eq!(scope.leq(guarded, maximum), Ok(true));
        assert_eq!(scope.leq(maximum, guarded), Ok(right == positive));
    }
}

#[test]
fn imax_order_across_mask_halves() {
    let params: Vec<_> = (1..=128).map(NameId).collect();
    let mut levels = Levels(vec![Param(params[63]), Param(params[127])]);
    let guarded = push(&mut levels, IMax(FIRST, SECOND));
    let maximum = push(&mut levels, Max(FIRST, SECOND));
    let mut scope = Scope::new(&levels, &params).unwrap();
    assert_eq!(scope.leq(guarded, maximum), Ok(true));
    assert_eq!(scope.leq(SECOND, guarded), Ok(true));
    assert_eq!(scope.leq(FIRST, guarded), Ok(false));
}

#[test]
fn imax_not_ge_left() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    let guarded = push(&mut levels, IMax(FIRST, SECOND));
    let positive = push(&mut levels, Succ(SECOND));
    let active = push(&mut levels, IMax(FIRST, positive));
    let values = evaluate(&levels, [1, 0]);
    assert_eq!(
        (values[FIRST.0 as usize], values[guarded.0 as usize]),
        (1, 0)
    );
    let mut scope = Scope::new(&levels, &PARAMS).unwrap();
    assert_eq!(scope.leq(FIRST, guarded), Ok(false));
    assert_eq!(scope.leq(FIRST, active), Ok(true));
}

#[test]
fn imax_base_pair_le() {
    let mut levels = Levels(vec![Param(PARAMS[0])]);
    let one = push(&mut levels, Succ(ZERO));
    let next = push(&mut levels, Succ(FIRST));
    let guarded = push(&mut levels, IMax(next, FIRST));
    let bound = push(&mut levels, Max(guarded, one));
    let combined = push(&mut levels, Max(bound, next));
    let mut scope = Scope::new(&levels, &PARAMS[..1]).unwrap();
    assert_eq!(scope.leq(combined, bound), Ok(true));
    assert_eq!(scope.leq(combined, guarded), Ok(false));
    let values = evaluate(&levels, [0, 0]);
    assert_eq!(
        (values[combined.0 as usize], values[bound.0 as usize]),
        (1, 1)
    );
}

#[test]
fn symbolic_order_matches_naturals() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    let one = push(&mut levels, Succ(ZERO));
    let next = push(&mut levels, Succ(FIRST));
    for left in [ZERO, FIRST, SECOND, one, next] {
        for right in [ZERO, FIRST, SECOND, one, next] {
            let guarded = push(&mut levels, IMax(left, right));
            push(&mut levels, Max(left, right));
            push(&mut levels, Succ(guarded));
            push(&mut levels, IMax(guarded, SECOND));
            push(&mut levels, IMax(FIRST, guarded));
        }
    }
    let values: Vec<_> = (0..=4)
        .flat_map(|first| (0..=4).map(move |second| [first, second]))
        .map(|assignment| evaluate(&levels, assignment))
        .collect();
    let mut scope = Scope::new(&levels, &[PARAMS[1], PARAMS[0]]).unwrap();
    for left in 0..=levels.0.len() {
        for right in 0..=levels.0.len() {
            let expected = values.iter().all(|row| row[left] <= row[right]);
            let (left, right) = (LevelId(left as u32), LevelId(right as u32));
            let forward = scope.leq(left, right).unwrap();
            assert_eq!(forward, expected, "{left:?} ≤ {right:?}");
            let equal = scope.sort(left).unwrap() == scope.sort(right).unwrap();
            assert_eq!(forward && scope.leq(right, left).unwrap(), equal);
        }
    }
}

#[test]
fn symbolic_order_scope() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    let next = push(&mut levels, Succ(FIRST));
    let guarded = push(&mut levels, IMax(FIRST, SECOND));
    let erased = push(&mut levels, IMax(FIRST, ZERO));
    let mut outer = Scope::new(&levels, &PARAMS).unwrap();
    outer.normalize(SECOND).unwrap();
    outer.normalize(next).unwrap();
    let arguments = [outer.memo[&SECOND].clone(), outer.memo[&next].clone()];
    let mut inner = Scope::instantiate(&levels, &PARAMS, arguments.into_iter()).unwrap();
    assert_eq!(inner.leq(FIRST, guarded), Ok(true));
    assert_eq!(inner.leq(FIRST, SECOND), Ok(false));
    let mut closed = Scope::new(&levels, &[]).unwrap();
    assert_eq!(
        closed.leq(ZERO, erased),
        Err(Invalid("unbound universe parameter"))
    );
    assert_eq!(
        closed.leq(erased, ZERO),
        Err(Invalid("unbound universe parameter"))
    );
}

#[test]
fn symbolic_order_limit() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    let maximum = push(&mut levels, Max(FIRST, SECOND));
    let mut scope = Scope::new(&levels, &PARAMS).unwrap();
    scope.normalize(maximum).unwrap();
    scope.budget = 5;
    assert_eq!(scope.leq(maximum, maximum), Err(LIMIT));
    scope.budget = 6;
    assert_eq!(scope.leq(maximum, maximum), Ok(true));
    assert_eq!(scope.budget, 0);
    assert_eq!(scope.leq(FIRST, SECOND), Err(LIMIT));
}
