use super::*;
use Level::{IMax, Max, Param, Succ};

const PARAMS: [NameId; 2] = [NameId(9), NameId(3)];

fn evaluate(levels: &Levels, assignment: [u32; 2]) -> Vec<u64> {
    let mut values = vec![0];
    for &node in &levels.0 {
        let get = |id: LevelId| values[id.0 as usize];
        let value = match node {
            Param(name) => {
                u64::from(assignment[PARAMS.iter().position(|item| *item == name).unwrap()])
            }
            Succ(child) => get(child) + 1,
            IMax(_, right) if get(right) == 0 => 0,
            IMax(left, right) | Max(left, right) => get(left).max(get(right)),
        };
        values.push(value);
    }
    values
}

#[test]
fn small_levels_match_natural_numbers() {
    let mut levels = Levels(PARAMS.map(Param).to_vec());
    for _ in 0..2 {
        let indices = 0..=levels.0.len() as u32;
        for left in indices.clone().map(LevelId) {
            levels.0.push(Succ(left));
            for right in indices.clone().map(LevelId) {
                levels.0.extend([Max(left, right), IMax(left, right)]);
            }
        }
    }
    let mut scope = Scope::new(&levels, &PARAMS).unwrap();
    let mut signatures = vec![Vec::new(); levels.0.len() + 1];
    for first in 0..=4 {
        for second in 0..=4 {
            let assignment = [first, second];
            for (index, expected) in evaluate(&levels, assignment).into_iter().enumerate() {
                let id = LevelId(index as u32);
                scope.normalize(id).unwrap();
                let actual = scope.memo[&id]
                    .0
                    .iter()
                    .map(|atom| atom.eval(assignment))
                    .max()
                    .unwrap_or(0);
                assert_eq!(actual, expected, "{id:?} at {assignment:?}");
                signatures[index].push(expected);
            }
        }
    }
    let mut classes = HashMap::new();
    for (index, signature) in signatures.into_iter().enumerate() {
        let next = classes.len();
        let expected = *classes.entry(signature).or_insert(next);
        assert_eq!(scope.sort(LevelId(index as u32)), Ok(expected));
    }
}

#[test]
fn simultaneous_universe_substitution() {
    let levels = Levels(vec![
        Param(PARAMS[0]),
        Param(PARAMS[1]),
        Succ(LevelId(1)),
        IMax(LevelId(1), LevelId(2)),
        Param(PARAMS[1]),
    ]);
    let mut outer = Scope::new(&levels, &PARAMS).unwrap();
    let initial = outer.sort(LevelId(4)).unwrap();
    let expected_first = outer.sort(LevelId(2)).unwrap();
    let substituted = outer
        .with_arguments(&PARAMS, &[LevelId(2), LevelId(3)], |inner| {
            assert_eq!(inner.sort(LevelId(1)), Ok(expected_first));
            inner.normalize(LevelId(4))?;
            Ok(inner.memo[&LevelId(4)].clone())
        })
        .unwrap();
    for first in 0..=4 {
        for second in 0..=4 {
            let result = substituted
                .0
                .iter()
                .map(|atom| atom.eval([first, second]))
                .max();
            assert_eq!(result, Some(u64::from(second.max(first + 1))));
        }
    }
    let zero = outer.with_arguments(&PARAMS, &[LevelId(3), LevelId::ZERO], |inner| {
        inner.sort(LevelId(4))
    });
    assert_eq!(zero, Ok(0));
    assert_eq!(outer.sort(LevelId(4)), Ok(initial));
    assert_eq!(outer.sort(LevelId(5)), Ok(expected_first));
    assert!(matches!(
        outer.with_arguments(&PARAMS, &[], |_| Ok(())),
        Err(Invalid(_))
    ));
}

#[test]
fn callback_error_restores_caller_scope_and_memo() {
    let levels = Levels(vec![Param(PARAMS[0]), Param(PARAMS[1]), Param(PARAMS[0])]);
    let mut outer = Scope::new(&levels, &PARAMS).unwrap();
    let first = outer.sort(LevelId(1)).unwrap();
    let second = outer.sort(LevelId(2)).unwrap();
    let memo = outer.memo.clone();

    let result = outer.with_arguments(&PARAMS[..1], &[LevelId(2)], |inner| {
        assert_eq!(inner.sort(LevelId(1)), Ok(second));
        inner.sort(LevelId(2))
    });
    assert_eq!(result, Err(Invalid("unbound universe parameter")));
    assert!(outer.memo == memo);
    assert_eq!(outer.sort(LevelId(3)), Ok(first));
}

#[test]
fn deep_shared_levels_and_limits() {
    let mut levels = Levels(vec![Succ(LevelId::ZERO)]);
    for index in 1..50_000 {
        levels.0.push(IMax(LevelId(index), LevelId(index)));
    }
    let mut scope = Scope::new(&levels, &[]).unwrap();
    assert_eq!(
        scope.sort(LevelId(50_000)).unwrap(),
        scope.sort_type(LevelId::ZERO).unwrap()
    );
    let mut limited = Scope::new(&levels, &[]).unwrap();
    limited.budget = 3;
    assert_eq!(limited.sort(LevelId(2)), Err(LIMIT));
    let params: Vec<_> = (1..=65).map(NameId).collect();
    assert!(Scope::new(&levels, &params[..64]).is_ok());
    assert!(matches!(Scope::new(&levels, &params), Err(Unsupported(_))));
}
