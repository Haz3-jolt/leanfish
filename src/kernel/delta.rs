#[cfg(test)]
mod tests;

use crate::CheckError::{self, Invalid};
use crate::level::LevelId;
use crate::term::NameId;

#[derive(Clone, Copy)]
pub(crate) struct Prefix(pub usize);

pub(crate) struct Checked<'a, Body> {
    pub name: NameId,
    pub ordinal: usize,
    pub params: &'a [NameId],
    pub definition: Option<Body>,
}

pub(crate) trait Substitution {
    fn with_arguments<Output>(
        &mut self,
        params: &[NameId],
        levels: &[LevelId],
        check: impl FnOnce(&mut Self) -> Result<Output, CheckError>,
    ) -> Result<Output, CheckError>;
}

impl Prefix {
    pub fn unfold<Body, Scope: Substitution, Output>(
        self,
        name: NameId,
        levels: &[LevelId],
        entry: Option<Checked<'_, Body>>,
        scope: &mut Scope,
        reduce: impl FnOnce(&mut Scope, Body, Prefix) -> Result<Output, CheckError>,
    ) -> Result<Option<Output>, CheckError> {
        let checked = entry.ok_or(Invalid("unknown constant"))?;
        if checked.name != name || checked.ordinal >= self.0 {
            return Err(Invalid("constant outside checked prefix"));
        }
        if checked.params.len() != levels.len() {
            return Err(Invalid("universe arity mismatch"));
        }
        let Some(body) = checked.definition else {
            return Ok(None);
        };
        scope.with_arguments(checked.params, levels, |instance| {
            reduce(instance, body, Prefix(checked.ordinal)).map(Some)
        })
    }
}

#[cfg(kani)]
#[kani::proof]
fn checked_delta_step() {
    struct Probe<'a> {
        params: &'a [NameId],
        levels: &'a [LevelId],
        entered: bool,
        fail: bool,
    }

    impl Substitution for Probe<'_> {
        fn with_arguments<Output>(
            &mut self,
            params: &[NameId],
            levels: &[LevelId],
            check: impl FnOnce(&mut Self) -> Result<Output, CheckError>,
        ) -> Result<Output, CheckError> {
            assert!(std::ptr::eq(params, self.params));
            assert!(std::ptr::eq(levels, self.levels));
            self.entered = true;
            if self.fail {
                return Err(Invalid("unbound universe parameter"));
            }
            check(self)
        }
    }

    let name = NameId(kani::any());
    let key = NameId(kani::any());
    let limit = kani::any();
    let ordinal = kani::any();
    let present: bool = kani::any();
    let definition: Option<u32> = kani::any();
    let formals = [NameId(kani::any()), NameId(kani::any())];
    let actuals = [LevelId::ZERO; 2];
    let arity: usize = kani::any();
    let count: usize = kani::any();
    kani::assume(arity <= 2 && count <= 2);
    let entry = present.then_some(Checked {
        name: key,
        ordinal,
        params: &formals[..arity],
        definition,
    });
    let eligible = present && key == name && ordinal < limit && arity == count;
    let mut scope = Probe {
        params: &formals[..arity],
        levels: &actuals[..count],
        entered: false,
        fail: kani::any(),
    };
    let fail: bool = kani::any();
    let mut called = false;
    let result = Prefix(limit).unfold(
        name,
        &actuals[..count],
        entry,
        &mut scope,
        |instance, body, next| {
            called = true;
            assert!(instance.entered && !instance.fail);
            assert_eq!(Some(body), definition);
            assert!(next.0 == ordinal && next.0 < limit);
            if fail {
                Err(crate::CheckError::Unsupported("scope limit"))
            } else {
                Ok(body)
            }
        },
    );
    assert_eq!(scope.entered, eligible && definition.is_some());
    assert_eq!(called, scope.entered && !scope.fail);
    kani::cover!(scope.entered && scope.fail);
    kani::cover!(called && !fail && arity == 2);
    kani::cover!(called && fail);
    kani::cover!(eligible && definition.is_none());
    kani::cover!(present && key == name && ordinal == limit && definition.is_some());
    if !eligible || (scope.entered && scope.fail) {
        assert!(matches!(result, Err(Invalid(_))));
    } else if called && fail {
        assert!(matches!(result, Err(crate::CheckError::Unsupported(_))));
    } else {
        assert_eq!(result, Ok(definition));
    }
}
