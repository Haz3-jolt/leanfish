use super::{Arena, CheckError, Declarations, Invalid, Judgment, Theorem, check_declaration};
use crate::term::Signature;

impl Signature {
    pub(super) fn is_rigid(&self) -> bool {
        self.is_opaque && self.params.is_empty()
    }
}

impl Judgment<'_> {
    pub(crate) fn check_entry(
        self,
        arena: &Arena,
        declaration: Theorem,
        prior: &Declarations,
        allows_scoped_products: bool,
    ) -> Result<Signature, CheckError> {
        let duplicate = prior.contains_key(&declaration.name);
        self.admit(declaration, duplicate, |decl, rule| {
            check_declaration(arena, decl, prior, rule, allows_scoped_products)
        })
    }

    fn admit(
        self,
        declaration: Theorem,
        already_declared: bool,
        check: impl FnOnce(&Theorem, Self) -> Result<(), CheckError>,
    ) -> Result<Signature, CheckError> {
        if already_declared {
            return Err(Invalid("duplicate declaration name"));
        }
        let transparent = matches!(self, Self::Definition);
        let is_opaque = matches!(self, Self::Opaque);
        check(&declaration, self)?;
        Ok(Signature {
            name: declaration.name,
            params: declaration.params,
            ty: declaration.ty,
            definition: transparent.then_some(declaration.value),
            is_opaque,
            recursor: None,
        })
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(32)]
fn admission() {
    use crate::term::{NameId, model_expr_id};

    let name = NameId(kani::any());
    let prior = [NameId(kani::any()), NameId(kani::any())];
    let params = [NameId(kani::any())];
    let count = usize::from(kani::any::<bool>());
    let ty = model_expr_id(kani::any());
    let value = model_expr_id(kani::any());
    let declaration = Theorem {
        name,
        params: params[..count].to_vec(),
        ty,
        value,
    };
    let opaque: bool = kani::any();
    let rule = if opaque {
        Judgment::Opaque
    } else {
        Judgment::Definition
    };
    let outcome: u8 = kani::any();
    let mut called = false;
    let result = rule.admit(declaration, prior.contains(&name), |decl, judgment| {
        called = true;
        assert!(decl.name != prior[0] && decl.name != prior[1]);
        assert_eq!(decl.name, name);
        assert_eq!(decl.ty, ty);
        assert_eq!(decl.value, value);
        assert_eq!(decl.params, params[..count]);
        assert_eq!(matches!(judgment, Judgment::Opaque), opaque);
        match outcome {
            0 => Err(Invalid("body")),
            1 => Err(CheckError::Unsupported("prerequisite")),
            _ => Ok(()),
        }
    });
    if name == prior[0] || name == prior[1] {
        kani::cover!(opaque);
        assert!(!called);
        assert!(matches!(result, Err(Invalid("duplicate declaration name"))));
        return;
    }
    assert!(called);
    match outcome {
        0 => {
            kani::cover!(opaque);
            assert!(matches!(result, Err(Invalid("body"))));
        }
        1 => {
            kani::cover!(opaque);
            assert!(matches!(
                result,
                Err(CheckError::Unsupported("prerequisite"))
            ));
        }
        _ => {
            kani::cover!(opaque && count == 0);
            kani::cover!(opaque && count == 1);
            kani::cover!(!opaque);
            let checked = result.unwrap();
            assert_eq!(checked.name, name);
            assert!(checked.recursor.is_none());
            assert_eq!(checked.ty, ty);
            assert_eq!(checked.params, params[..count]);
            assert_eq!(checked.definition, if opaque { None } else { Some(value) });
            assert_eq!(checked.is_opaque, opaque);
            assert_eq!(checked.is_rigid(), opaque && count == 0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::LevelId;
    use crate::term::{Expr, NameId};

    #[test]
    fn delta_boundary() {
        let mut arena = Arena::default();
        let value = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
        let level = arena
            .levels
            .push(1, crate::level::Level::Succ(LevelId::ZERO))
            .unwrap();
        let ty = arena.push(1, Expr::Sort(level)).unwrap();
        for (rule, expected) in [
            (Judgment::Opaque, None),
            (Judgment::Definition, Some(value)),
        ] {
            let decl = Theorem {
                name: NameId(1),
                params: vec![],
                ty,
                value,
            };
            let checked = rule
                .check_entry(&arena, decl, &Declarations::new(), true)
                .unwrap();
            assert_eq!(checked.ty, ty);
            assert_eq!(checked.definition, expected);
        }
    }
}
