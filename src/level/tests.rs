use super::*;
use Level::{IMax, Max, Param, Succ};

const PARAMS: [NameId; 2] = [NameId(9), NameId(3)];

#[test]
fn identity_slots_follow_declaration_order_and_visit_shared_levels_once() {
    let params = [PARAMS[1], NameId(4), PARAMS[0]];
    let levels = Levels(vec![
        Param(PARAMS[0]),
        Param(PARAMS[1]),
        Succ(LevelId(2)),
        IMax(LevelId(1), LevelId(3)),
        Max(LevelId(4), LevelId(4)),
    ]);
    let mut scope = Scope::new(&levels, &[]).unwrap();
    scope.budget = 5;
    assert_eq!(scope.parameter_slots(LevelId(5), &params), Ok(vec![0, 2]));
    assert_eq!(scope.parameter_slots(LevelId(5), &PARAMS), Ok(vec![0, 1]));
    let reordered = [NameId(4), PARAMS[0], PARAMS[1]];
    assert_eq!(
        scope.parameter_slots(LevelId(5), &reordered),
        Ok(vec![1, 2])
    );
    assert_eq!(scope.parameter_slots(LevelId::ZERO, &params), Ok(vec![]));
    assert_eq!(scope.parameter_slots(LevelId(1), &params), Err(LIMIT));
}

#[test]
fn discarded_imax_checks_scope_without_normalizing_or_poisoning_live_uses() {
    let levels = Levels(vec![
        Param(PARAMS[0]),
        Param(PARAMS[1]),
        IMax(LevelId(1), LevelId(1)),
        IMax(LevelId(3), LevelId(2)),
        Succ(LevelId::ZERO),
    ]);
    let mut caller = Scope::new(&levels, &PARAMS).unwrap();
    let arguments = [LevelId(5), LevelId::ZERO];
    let one = caller.sort(LevelId(5)).unwrap();
    caller
        .with_arguments(&PARAMS, &arguments, |scope| {
            scope.budget = 4;
            assert_eq!(scope.sort(LevelId(4)), Ok(0));
            assert_eq!(scope.budget, 0);
            scope.budget = 32;
            assert_eq!(scope.sort(LevelId(3)), Ok(one));
            Ok(())
        })
        .unwrap();
    assert_eq!(
        caller.with_arguments(&PARAMS, &[LevelId(5); 2], |scope| scope.sort(LevelId(4))),
        Ok(one)
    );
    caller
        .with_arguments(&PARAMS[1..], &[LevelId::ZERO], |scope| {
            for _ in 0..2 {
                assert_eq!(
                    scope.sort(LevelId(4)),
                    Err(Invalid("unbound universe parameter"))
                );
            }
            Ok(())
        })
        .unwrap();
}

#[test]
fn live_imax_stops_only_when_the_original_atom_is_covered() {
    let left = Atom::parameter(0);
    let first = Atom::parameter(1);
    let second = Atom::parameter(2);
    let lower = Normal(vec![left]);
    for cover in [left, left.successor().unwrap()] {
        let upper = Normal(vec![cover, first, second]);
        let mut budget = upper.0.len() + 1;
        assert!(lower.join(&upper, true, &mut budget).unwrap() == upper);
        assert_eq!(budget, 0);
    }

    let partial = Normal(vec![left.when_positive(first), second]);
    let mut budget = partial.0.len() + 1;
    let incomplete = lower.join(&partial, true, &mut budget);
    assert!(matches!(incomplete, Err(LIMIT)));
    budget = 2 * (partial.0.len() + 1);
    let joined = lower.join(&partial, true, &mut budget).unwrap();
    assert!(joined.0.contains(&left.when_positive(second)));
    assert!(!joined.0.contains(&left));
}

#[test]
fn field_bound_is_not_impredicative_product() {
    let levels = Levels(vec![
        Param(PARAMS[0]),
        Param(PARAMS[1]),
        Max(LevelId(1), LevelId(2)),
        IMax(LevelId(1), LevelId(2)),
    ]);
    let mut scope = Scope::new(&levels, &PARAMS).unwrap();
    let [left, right, max, imax] = [1, 2, 3, 4].map(|id| scope.sort(LevelId(id)).unwrap());
    assert!(scope.leq(left, max).unwrap());
    assert!(scope.leq(right, imax).unwrap());
    assert!(!scope.leq(left, imax).unwrap());
    assert!(!scope.leq(left, 0).unwrap());
    assert!(!scope.leq(max, right).unwrap());
}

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
                    .as_ref()
                    .unwrap()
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
            Ok(inner.memo[&LevelId(4)].as_ref().unwrap().clone())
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
fn interned_universes_rebind_simultaneously() {
    let levels = Levels(vec![
        Param(PARAMS[0]),
        Param(PARAMS[1]),
        Succ(LevelId(1)),
        IMax(LevelId(1), LevelId(2)),
    ]);
    let mut scope = Scope::new(&levels, &PARAMS).unwrap();
    let first = scope.sort(LevelId(1)).unwrap();
    let second = scope.sort(LevelId(2)).unwrap();
    let successor = scope.successor(first).unwrap();
    let expected = scope
        .with_arguments(&PARAMS, &[LevelId(2), LevelId(3)], |instance| {
            instance.sort(LevelId(4))
        })
        .unwrap();
    let caller = scope.enter_sorts(&PARAMS, &[second, successor]).unwrap();
    assert_eq!(scope.sort(LevelId(4)), Ok(expected));
    let nested = scope.enter_sorts(&PARAMS, &[successor, 0]).unwrap();
    assert_eq!(scope.sort(LevelId(4)), Ok(0));
    scope.restore(nested);
    assert_eq!(scope.sort(LevelId(4)), Ok(expected));
    scope.restore(caller);
    assert_eq!(scope.sort(LevelId(1)), Ok(first));
    assert_eq!(scope.sort(LevelId(2)), Ok(second));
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
    limited.budget = 128;
    limited.charge_arguments(&[LevelId::ZERO; 128]).unwrap();
    assert_eq!(limited.charge_arguments(&[LevelId::ZERO]), Err(LIMIT));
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
    let mut args: Vec<_> = (0..128).map(slot).collect();
    let mut instantiate = |arguments: &[LevelId], root| {
        caller
            .with_arguments(&params, arguments, |scope| scope.sort(root))
            .unwrap()
    };
    let original = instantiate(&args, LevelId(132));
    assert_eq!(original, instantiate(&args, LevelId(134)));
    let swapped = instantiate(&args, LevelId(137));
    assert_ne!(original, swapped);
    args.swap(64, 65);
    assert_eq!(swapped, instantiate(&args, LevelId(132)));
    args[64] = LevelId::ZERO;
    args[99] = LevelId::ZERO;
    assert_eq!(instantiate(&args, LevelId(132)), 0);
    caller.budget = 4;
    assert_eq!(caller.sort(LevelId(134)), Err(LIMIT));
}
