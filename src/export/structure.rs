use crate::CheckError::{self, Invalid};
use crate::Declarations;
use crate::term::Signature;
use std::collections::HashSet;

mod natural;
pub(crate) use natural::CheckedNat;

#[derive(Debug, Eq, PartialEq)]
pub struct CheckedGroup(pub(super) Vec<Signature>);

impl CheckedGroup {
    #[cfg(test)]
    fn new(
        family: Signature,
        constructors: impl IntoIterator<Item = Signature>,
        recursor: Signature,
    ) -> Self {
        Self(
            std::iter::once(family)
                .chain(constructors)
                .chain([recursor])
                .collect(),
        )
    }
    pub fn publish(self, declarations: &mut Declarations) -> Result<(), CheckError> {
        let mut names = HashSet::with_capacity(self.0.len());
        for member in &self.0 {
            if !names.insert(member.name) || declarations.contains_key(&member.name) {
                return Err(Invalid("duplicate declaration name"));
            }
        }
        declarations.extend(self.0.into_iter().map(|member| (member.name, member)));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::level::LevelId;
    use crate::term::{Arena, Expr, NameId};

    fn signature(name: u32) -> Signature {
        Signature {
            name: NameId(name),
            params: Vec::new(),
            ty: Arena::default().push(0, Expr::Sort(LevelId::ZERO)).unwrap(),
            inductive: None,
            body: None,
            recursor: None,
        }
    }

    #[test]
    fn publishes_empty_unary_and_binary_families() {
        for count in 0..=2 {
            let constructors = (2..2 + count).map(signature);
            let group = CheckedGroup::new(signature(1), constructors, signature(2 + count));
            let expected: Vec<_> = (1..=2 + count).map(signature).collect();
            assert_eq!(group.0, expected);

            let mut declarations = Declarations::new();
            group.publish(&mut declarations).unwrap();
            assert_eq!(declarations.len(), expected.len());
            for member in expected {
                assert_eq!(declarations.get(&member.name), Some(&member));
            }
        }
    }

    #[test]
    fn duplicate_constructors_publish_nothing() {
        let group = CheckedGroup::new(signature(1), [signature(2), signature(2)], signature(3));
        let mut declarations = Declarations::new();
        assert_eq!(
            group.publish(&mut declarations),
            Err(Invalid("duplicate declaration name"))
        );
        assert!(declarations.is_empty());
    }

    #[test]
    fn recursor_collision_preserves_environment() {
        let group = CheckedGroup::new(signature(1), [signature(2), signature(3)], signature(4));
        let mut existing = signature(4);
        existing.params.push(NameId(5));
        let mut declarations = Declarations::from([(existing.name, existing)]);
        assert_eq!(
            group.publish(&mut declarations),
            Err(Invalid("duplicate declaration name"))
        );
        assert_eq!(declarations.len(), 1);
        assert_eq!(declarations[&NameId(4)].params, [NameId(5)]);
    }
}
