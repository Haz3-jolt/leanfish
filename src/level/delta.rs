use super::*;
use crate::kernel::delta::{Checked, Prefix, Substitution};
use crate::term::{Arena, Expr, ExprId};

impl Substitution for Scope<'_> {
    fn with_arguments<Output>(
        &mut self,
        params: &[NameId],
        levels: &[LevelId],
        check: impl FnOnce(&mut Self) -> Result<Output, CheckError>,
    ) -> Result<Output, CheckError> {
        let mut arguments = Vec::new();
        for level in levels {
            self.normalize(*level)?;
            arguments.push(self.memo[level].clone());
        }
        let mut instance = Scope::instantiate(self.levels, params, arguments.into_iter())?;
        instance.sorts = std::mem::take(&mut self.sorts);
        instance.budget = self.budget;
        let result = check(&mut instance);
        self.budget = instance.budget;
        self.sorts = instance.sorts;
        result
    }
}

fn unfold_sort(
    arena: &Arena,
    caller: &mut Scope,
    params: &[NameId],
    value: ExprId,
    actuals: &[LevelId],
) -> Result<Option<usize>, CheckError> {
    let alias = Checked {
        name: NameId(1),
        ordinal: 0,
        params,
        definition: Some(value),
    };
    Prefix(1).unfold(
        NameId(1),
        actuals,
        Some(alias),
        caller,
        |instance, body, _| {
            let Expr::Sort(level) = *arena.get(body) else {
                return Err(Unsupported("not a sort head"));
            };
            instance.sort(level)
        },
    )
}

#[test]
fn delta_sort_shadowing() {
    let mut arena = Arena::default();
    let param = NameId(2);
    let level = arena.levels.push(1, Level::Param(param)).unwrap();
    let successor = arena.levels.push(2, Level::Succ(level)).unwrap();
    let fresh = arena.levels.push(3, Level::Param(param)).unwrap();
    let unknown = arena.levels.push(4, Level::Param(NameId(3))).unwrap();
    let body = arena.push(0, Expr::Sort(level)).unwrap();
    let mut caller = Scope::new(&arena.levels, &[param]).unwrap();
    let original = caller.sort(level).unwrap();
    let inferred = caller.sort_type(level).unwrap();
    let mut reduce = |actual| unfold_sort(&arena, &mut caller, &[param], body, &[actual]);
    assert_eq!(reduce(successor), Ok(Some(inferred)));
    assert_eq!(reduce(level), Ok(Some(original)));
    assert_ne!(original, inferred);
    assert_eq!(reduce(LevelId::ZERO), Ok(Some(0)));
    assert!(matches!(reduce(unknown), Err(Invalid(_))));
    assert_eq!(caller.sort(fresh), Ok(original));
}

#[test]
fn delta_arguments_are_simultaneous() {
    let mut arena = Arena::default();
    let params = [NameId(2), NameId(3)];
    let first = arena.levels.push(1, Level::Param(params[0])).unwrap();
    let second = arena.levels.push(2, Level::Param(params[1])).unwrap();
    let next = arena.levels.push(3, Level::Succ(first)).unwrap();
    let body_level = arena.levels.push(4, Level::IMax(first, second)).unwrap();
    let expected = arena.levels.push(5, Level::IMax(second, next)).unwrap();
    let body = arena.push(0, Expr::Sort(body_level)).unwrap();
    let mut caller = Scope::new(&arena.levels, &params).unwrap();
    let wrong = caller.sort(body_level).unwrap();
    let right = caller.sort(expected).unwrap();
    assert_ne!(wrong, right);
    assert_eq!(
        unfold_sort(&arena, &mut caller, &params, body, &[second, next]),
        Ok(Some(right))
    );
    assert_eq!(caller.sort(body_level), Ok(wrong));
}
