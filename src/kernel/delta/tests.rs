use super::*;
use crate::CheckError::Unsupported;
use crate::level::{Levels, Scope};

const ALIAS: NameId = NameId(1);
const OTHER: NameId = NameId(2);

fn entry(name: NameId, ordinal: usize, definition: Option<NameId>) -> Checked<'static, NameId> {
    Checked {
        name,
        ordinal,
        params: &[NameId(3)],
        definition,
    }
}

#[test]
fn delta_never_exposes_ineligible_bodies() {
    let levels = [LevelId::ZERO];
    let prefix = Prefix(1);
    let arena = Levels::default();
    let mut scope = Scope::new(&arena, &[]).unwrap();
    let never = |_: &mut Scope, _, _| -> Result<(), CheckError> { unreachable!() };
    for invalid in [
        None,
        Some(entry(OTHER, 0, Some(ALIAS))),
        Some(entry(ALIAS, 1, Some(ALIAS))),
        Some(entry(ALIAS, 2, Some(OTHER))),
    ] {
        assert!(matches!(
            prefix.unfold(ALIAS, &levels, invalid, &mut scope, never),
            Err(Invalid(_))
        ));
    }
    for definition in [None, Some(OTHER)] {
        for actuals in [&[][..], &[LevelId::ZERO; 2]] {
            let checked = entry(ALIAS, 0, definition);
            assert!(matches!(
                prefix.unfold(ALIAS, actuals, Some(checked), &mut scope, never),
                Err(Invalid("universe arity mismatch"))
            ));
        }
    }
    let opaque = entry(ALIAS, 0, None);
    assert_eq!(
        prefix.unfold(ALIAS, &levels, Some(opaque), &mut scope, never),
        Ok(None)
    );
}

#[test]
fn delta_decreasing_prefix_blocks_cycles() {
    let outer = || Some(entry(ALIAS, 1, Some(OTHER)));
    let inner = Some(entry(OTHER, 0, Some(ALIAS)));
    let arena = Levels::default();
    let mut scope = Scope::new(&arena, &[]).unwrap();
    let levels = &[LevelId::ZERO];
    let result = Prefix(2).unfold(ALIAS, levels, outer(), &mut scope, |scope, name, prefix| {
        assert_eq!(prefix.0, 1);
        prefix.unfold(name, levels, inner, scope, |scope, name, prefix| {
            assert_eq!(prefix.0, 0);
            prefix.unfold(
                name,
                levels,
                outer(),
                scope,
                |_, _, _| -> Result<(), CheckError> { unreachable!() },
            )
        })
    });
    assert_eq!(result, Err(Invalid("constant outside checked prefix")));
}

#[test]
fn delta_preserves_unresolved_prerequisites() {
    let checked = entry(ALIAS, 0, Some(OTHER));
    let arena = Levels::default();
    let mut scope = Scope::new(&arena, &[]).unwrap();
    let result = Prefix(1).unfold(
        ALIAS,
        &[LevelId::ZERO],
        Some(checked),
        &mut scope,
        |_, _, _| Err::<(), _>(Unsupported("application in a type")),
    );
    assert_eq!(result, Err(Unsupported("application in a type")));
}
