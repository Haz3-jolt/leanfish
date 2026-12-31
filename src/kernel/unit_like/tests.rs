use super::{CheckError, unit_like as decision};
use decision::{CheckedTypes, Head, is_unit_like};
#[path = "../../../tests/fixtures/unit_types.rs"]
mod fixture;
use CheckError::{Invalid, Unsupported};
use fixture::{Ty::*, *};

#[test]
fn unit_like_empty_fields() {
    let empty = Data {
        constructors: 0,
        indexed: false,
        eta: false,
        fields: &[],
    };
    assert_eq!(is_unit_like(&mut Scope::default(), UNIT), Ok(true));
    assert_eq!(is_unit_like(&mut Scope::default(), empty), Ok(false));
}

#[test]
fn unit_like_instantiated_fields() {
    assert_eq!(is_unit_like(&mut Scope::default(), CERTIFIED), Ok(true));
    assert_eq!(
        is_unit_like(&mut Scope::default(), record(&[Refl(0)])),
        Err(Invalid("unbound local"))
    );
}

#[test]
fn unit_like_dependent_product() {
    let mut scope = Scope(vec![BOOL]);
    assert_eq!(is_unit_like(&mut scope, DEPENDENT), Ok(true));
    assert_eq!(is_unit_like(&mut scope, Pi(&UNIT, &Tag(1))), Ok(true));
    assert_eq!(
        is_unit_like(&mut scope, Pi(&UNIT, &Tag(0))),
        Err(Invalid("Tag expects Bool"))
    );
    assert_eq!(scope.0, [BOOL]);
}

#[test]
fn non_unit_field_preserves_mismatch() {
    for ty in [record(&[BOOL]), record(&[UNIT, BOOL])] {
        assert_eq!(compare(&[ty, ty], 0, 1), Ok(false));
    }
}

#[test]
fn non_unit_product_preserves_mismatch() {
    let ty = Pi(&UNIT, &BOOL);
    assert_eq!(compare(&[ty, ty], 0, 1), Ok(false));
}

#[test]
fn no_eta_declaration_vs_equality() {
    assert_eq!(compare(&[NO_ETA], 0, 0), Ok(true));
    assert_eq!(compare(&[NO_ETA, NO_ETA], 0, 1), Ok(false));
}

#[test]
fn indexed_unit_is_unsupported() {
    assert!(matches!(
        compare(&[INDEXED, INDEXED], 0, 1),
        Err(Unsupported(_))
    ));
}

#[test]
fn unit_like_requires_common_type() {
    assert_eq!(compare(&[UNIT, UNIT], 0, 1), Ok(true));
    assert_eq!(
        compare(&[UNIT, CERTIFIED], 0, 1),
        Err(Invalid("different types"))
    );
    assert_eq!(compare(&[UNIT], 0, 1), Err(Invalid("unbound term")));
    assert_eq!(compare(&[BOOL], 0, 0), Ok(true));
}

#[test]
fn unit_like_missing_prerequisites() {
    enum Partial {
        Metadata,
        Field,
        Binder,
        Cycle,
    }
    impl CheckedTypes for Partial {
        type Ty = ();
        fn head(&mut self, (): ()) -> Result<Head, CheckError> {
            match self {
                Self::Metadata => Err(Unsupported("metadata")),
                Self::Field => Ok(Head::Data {
                    constructors: 1,
                    indexed: false,
                    eta: true,
                    fields: 1,
                }),
                Self::Binder | Self::Cycle => Ok(Head::Product),
            }
        }
        fn field(&mut self, (): (), _: usize) -> Result<(Self, ()), CheckError> {
            Err(Unsupported("instantiation"))
        }
        fn codomain(&mut self, (): ()) -> Result<(Self, ()), CheckError> {
            match self {
                Self::Cycle => Ok((Self::Cycle, ())),
                _ => Err(Unsupported("fresh binder")),
            }
        }
    }
    for mut ctx in [
        Partial::Metadata,
        Partial::Field,
        Partial::Binder,
        Partial::Cycle,
    ] {
        assert!(matches!(is_unit_like(&mut ctx, ()), Err(Unsupported(_))));
    }
}
