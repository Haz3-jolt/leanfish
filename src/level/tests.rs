use super::*;
use Level::{IMax, Max, Param, Succ};

pub(super) const PARAMS: [NameId; 2] = [NameId(9), NameId(3)];

pub(super) fn evaluate(levels: &Levels, assignment: [u32; 2]) -> Vec<u64> {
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
    ]);
    let mut outer = Scope::new(&levels, &PARAMS).unwrap();
    outer.normalize(LevelId(3)).unwrap();
    outer.normalize(LevelId(2)).unwrap();
    let arguments = [
        outer.memo[&LevelId(2)].clone(),
        outer.memo[&LevelId(3)].clone(),
    ];
    let mut inner = Scope::instantiate(&levels, &PARAMS, arguments.into_iter()).unwrap();
    inner.normalize(LevelId(4)).unwrap();
    for first in 0..=4 {
        for second in 0..=4 {
            let result = inner.memo[&LevelId(4)]
                .0
                .iter()
                .map(|atom| atom.eval([first, second]))
                .max();
            assert_eq!(result, Some(u64::from(second.max(first + 1))));
        }
    }
    let mut zero = Scope::instantiate(
        &levels,
        &PARAMS,
        [outer.memo[&LevelId(3)].clone(), Normal::default()].into_iter(),
    )
    .unwrap();
    assert_eq!(zero.sort(LevelId(4)), Ok(0));
    assert!(matches!(
        Scope::instantiate(&levels, &PARAMS, std::iter::empty()),
        Err(Invalid(_))
    ));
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
    let params: Vec<_> = (1..=129).map(NameId).collect();
    assert!(Scope::new(&levels, &params[..128]).is_ok());
    assert!(matches!(Scope::new(&levels, &params), Err(Unsupported(_))));
}

#[test]
fn wide_simultaneous_substitution() {
    let params: Vec<_> = (1..=128).map(NameId).collect();
    let mut levels = Levels(params.iter().copied().map(Param).collect());
    let slot = |index: u32| LevelId(index + 1);
    levels.0.extend([
        Max(slot(63), slot(65)),
        IMax(LevelId(129), slot(64)),
        IMax(LevelId(129), slot(99)),
        Max(LevelId(130), LevelId(131)),
        Max(slot(64), slot(99)),
        IMax(LevelId(129), LevelId(133)),
        Max(slot(63), slot(64)),
        Max(slot(65), slot(99)),
        IMax(LevelId(135), LevelId(136)),
    ]);
    let mut caller = Scope::new(&levels, &params).unwrap();
    let mut sorts = std::collections::HashSet::from([0]);
    for index in 0..128 {
        assert!(sorts.insert(caller.sort(slot(index)).unwrap()));
    }
    let mut args: Vec<_> = (0..128)
        .map(|index| caller.memo[&slot(index)].clone())
        .collect();
    let normalize = |arguments: Vec<Normal>, root| {
        let mut scope = Scope::instantiate(&levels, &params, arguments.into_iter()).unwrap();
        scope.normalize(root).unwrap();
        scope.memo.remove(&root).unwrap()
    };
    let original = normalize(args.clone(), LevelId(132));
    assert!(original == normalize(args.clone(), LevelId(134)));
    let swapped = normalize(args.clone(), LevelId(137));
    assert!(original != swapped);
    args.swap(64, 65);
    assert!(swapped == normalize(args.clone(), LevelId(132)));
    args[64] = Normal::default();
    args[99] = Normal::default();
    assert!(normalize(args, LevelId(132)).0.is_empty());
    caller.budget = 4;
    assert_eq!(caller.sort(LevelId(134)), Err(LIMIT));
}
