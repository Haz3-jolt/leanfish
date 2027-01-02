#[cfg(test)]
mod tests;

use crate::CheckError::{self, Invalid, Unsupported};
use crate::term::{ExprId, Theorem};

#[derive(Clone, Copy, Debug)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub(super) enum Rule {
    Definition,
    Theorem,
    OpaqueWitness,
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub(super) enum Denial {
    Unsafe,
    UnverifiedPartial,
}

#[derive(Debug)]
pub(super) struct Entry {
    declaration: Theorem,
    trust: Result<Rule, Denial>,
}

impl Entry {
    pub(super) fn quarantine(declaration: Theorem, reason: Denial) -> Self {
        Self {
            declaration,
            trust: Err(reason),
        }
    }

    pub(super) fn publish<'prefix, Dependencies>(
        declaration: Theorem,
        rule: Rule,
        mut dependencies: impl FnMut(ExprId) -> Dependencies,
        check: impl FnOnce(&Theorem) -> Result<(), CheckError>,
    ) -> Result<Self, CheckError>
    where
        Dependencies: IntoIterator<Item = Result<&'prefix Entry, CheckError>>,
    {
        for root in [declaration.ty, declaration.value] {
            for dependency in dependencies(root) {
                dependency?.safe_signature()?;
            }
        }
        check(&declaration)?;
        Ok(Self {
            declaration,
            trust: Ok(rule),
        })
    }

    pub(super) fn safe_signature(&self) -> Result<ExprId, CheckError> {
        match self.trust {
            Ok(_) => Ok(self.declaration.ty),
            Err(Denial::Unsafe) => Err(Invalid("unsafe declaration dependency")),
            Err(Denial::UnverifiedPartial) => Err(Unsupported("unverified partial interface")),
        }
    }

    pub(super) fn delta_body(&self) -> Option<ExprId> {
        match self.trust {
            Ok(Rule::Definition) => Some(self.declaration.value),
            _ => None,
        }
    }
}

#[cfg(kani)]
fn candidate(name: u32) -> Theorem {
    use crate::term::{Arena, Expr, NameId};
    let mut arena = Arena::default();
    Theorem {
        name: NameId(name),
        params: Vec::new(),
        ty: arena.push(0, Expr::BVar(0)).unwrap(),
        value: arena.push(1, Expr::BVar(1)).unwrap(),
    }
}

#[cfg(kani)]
fn prior(name: u32) -> (Entry, Result<Rule, Denial>) {
    let expected = kani::any();
    let entry = match expected {
        Ok(rule) => Entry::publish(candidate(name), rule, |_| [], |_| Ok(())).unwrap(),
        Err(denial) => Entry::quarantine(candidate(name), denial),
    };
    (entry, expected)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn safety_permissions() {
    let (entry, expected) = prior(1);
    let signature = entry.safe_signature();
    let body = entry.delta_body();
    match expected {
        Ok(Rule::Definition) => {
            assert_eq!(signature.unwrap(), entry.declaration.ty);
            assert_eq!(body, Some(entry.declaration.value));
        }
        Ok(Rule::Theorem | Rule::OpaqueWitness) => {
            assert_eq!(signature.unwrap(), entry.declaration.ty);
            assert!(body.is_none());
        }
        Err(Denial::Unsafe) => {
            assert!(matches!(signature, Err(Invalid(_))));
            assert!(body.is_none());
        }
        Err(Denial::UnverifiedPartial) => {
            assert!(matches!(signature, Err(Unsupported(_))));
            assert!(body.is_none());
        }
    }
    kani::cover!(body.is_some());
    kani::cover!(matches!(expected, Ok(Rule::Theorem)));
    kani::cover!(matches!(expected, Ok(Rule::OpaqueWitness)));
    kani::cover!(matches!(expected, Err(Denial::Unsafe)));
    kani::cover!(matches!(expected, Err(Denial::UnverifiedPartial)));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn safe_prefix_publication() {
    let (first, type_trust) = prior(1);
    let (second, value_trust) = prior(2);
    let (shared, shared_trust) = prior(3);
    let decl = candidate(4);
    let ty = decl.ty;
    let valid = kani::any();
    let resolved = kani::any();
    let rule = kani::any();
    let result = Entry::publish(
        decl,
        rule,
        |root| {
            let common = if resolved {
                Ok(&shared)
            } else {
                Err(Unsupported("missing prerequisite"))
            };
            [Ok(if root == ty { &first } else { &second }), common]
        },
        |_| {
            if valid {
                Ok(())
            } else {
                Err(Invalid("typing"))
            }
        },
    );
    let ready = valid && resolved && shared_trust.is_ok();
    let allowed = ready && type_trust.is_ok() && value_trust.is_ok();
    assert_eq!(result.is_ok(), allowed);
    if let Ok(entry) = result {
        assert_eq!(entry.safe_signature().unwrap(), ty);
        assert_eq!(
            entry.delta_body().is_some(),
            matches!(rule, Rule::Definition)
        );
        kani::cover!(matches!(rule, Rule::OpaqueWitness));
        kani::cover!(entry.delta_body().is_some());
    }
    kani::cover!(ready && type_trust.is_ok() && value_trust.is_err());
    kani::cover!(ready && type_trust.is_err() && value_trust.is_ok());
    kani::cover!(valid && !resolved && type_trust.is_ok());
}
