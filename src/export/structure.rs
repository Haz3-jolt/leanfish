use super::{Arena, Decoder, Expr, ExprId, Inductive, Level, LevelId, NameId, Object};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::term::{ConstructorInfo, InductiveInfo, Recursor, Signature, StructureRecursor};
use std::collections::HashSet;
use std::io::BufRead;
use std::iter::once;

mod schema;
mod singleton;
use schema::{Node, Schema};

#[derive(Debug, Eq, PartialEq)]
pub struct CheckedGroup(Vec<Signature>);

fn project(arena: &Arena, id: ExprId) -> Option<Node<NameId, ExprId>> {
    let param = |level| match arena.levels.get(level)? {
        Level::Param(name) => Some(name),
        _ => None,
    };
    Some(match *arena.get(id) {
        Expr::Sort(level) => match arena.levels.get(level)? {
            Level::Param(name) => Node::Sort(name),
            Level::Succ(LevelId::ZERO) => Node::Type(None),
            Level::Succ(base) => Node::Type(Some(param(base)?)),
            _ => return None,
        },
        Expr::Const { name, ref levels } => Node::Const(
            name,
            match &**levels {
                [] => None,
                [level] => Some(param(*level)?),
                _ => return None,
            },
        ),
        Expr::BVar(index) => Node::Var(index),
        Expr::Pi { domain, body } => Node::Pi(domain, body),
        Expr::Lam { domain, body } => Node::Lam(domain, body),
        Expr::App { function, argument } => Node::App(function, argument),
        Expr::Let { .. } | Expr::Proj { .. } => return None,
    })
}

impl Inductive {
    pub(super) fn check_semantics(
        self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<CheckedGroup, CheckError> {
        let ([Object(owner)], [Object(rec)]) = (&*self.types, &*self.recs) else {
            return Err(Unsupported("group size"));
        };
        let mut info = InductiveInfo {
            family: decoder.name(owner.decl.name)?,
            num_params: owner.num_params as usize,
            num_indices: owner.num_indices as usize,
            num_motives: rec.num_motives as usize,
            num_minors: rec.num_minors as usize,
            has_projections: owner.has_projections,
            has_eta: owner.has_eta,
            k: rec.k,
            constructors: Vec::new(),
        };
        for Object(rule) in &rec.rules {
            info.constructors.push(ConstructorInfo {
                name: decoder.name(rule.ctor)?,
                num_fields: rule.nfields as usize,
                rhs: Some(arena.resolve(rule.rhs)?),
            });
        }
        let has_rules = !rec.rules.is_empty();
        let mut group = if let [Object(ctor)] = &*self.ctors
            && owner.num_params == 0
            && owner.num_indices == 0
            && ctor.num_fields == 0
        {
            let group = singleton::check(owner, ctor, rec, decoder, arena)?;
            if !has_rules {
                info.constructors.push(ConstructorInfo {
                    name: decoder.name(ctor.decl.name)?,
                    num_fields: 0,
                    rhs: None,
                });
            }
            group
        } else {
            let group = self.validate(decoder, arena)?;
            if (info.has_projections || info.has_eta)
                && !matches!(
                    group.0.last().and_then(|sig| sig.recursor.as_ref()),
                    Some(Recursor::Structure(_))
                )
            {
                return Err(Unsupported("unchecked structure metadata"));
            }
            group
        };
        if info.has_eta && !info.has_projections {
            return Err(Invalid("structure eta requires projections"));
        }
        if has_rules {
            let recursor = group.0.last_mut().ok_or(Unsupported("missing recursor"))?;
            recursor.inductive = Some(Box::new(info.clone()));
        }
        group.0[0].inductive = Some(Box::new(info));
        Ok(group)
    }

    fn validate(
        self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<CheckedGroup, CheckError> {
        let ([Object(owner)], [Object(rec)]) = (&*self.types, &*self.recs) else {
            return Err(Unsupported("group size"));
        };
        if owner.is_rec && self.ctors.len() > 1 {
            return self.check_recursive(decoder, arena);
        }
        let [Object(ctor)] = &*self.ctors else {
            if self.ctors.iter().all(|Object(ctor)| ctor.num_fields == 0) {
                return super::inductive::enumeration::check(&self, decoder, arena);
            }
            return Err(Unsupported("group size"));
        };
        if owner.num_params == 2 && owner.num_indices == 1 {
            return owner.check_indexed(ctor, rec, decoder, arena);
        }
        if owner.num_params != 1 || owner.num_indices != 0 || ctor.num_fields != 1 {
            return Err(Unsupported("structure shape"));
        }
        if owner.is_unsafe
            || ctor.is_unsafe
            || rec.is_unsafe
            || owner.is_rec
            || owner.is_impredicative
            || owner.is_k
            || rec.k
            || !owner.has_large_elim
        {
            return Err(Unsupported("structure elimination mode"));
        }
        let [Object(rule)] = &*rec.rules else {
            return Err(Unsupported("rule count"));
        };
        let family = owner.decl.signature(decoder, arena)?;
        let constructor = ctor.decl.signature(decoder, arena)?;
        let mut recursor = rec.decl.signature(decoder, arena)?;
        let universe = match family.params.as_slice() {
            [] => None,
            [level] => Some(*level),
            _ => return Err(Unsupported("structure universes")),
        };
        let Some((&target, remaining)) = recursor.params.split_first() else {
            return Err(Invalid("missing elimination universe"));
        };
        if remaining != family.params {
            return Err(Invalid("inconsistent structure universes"));
        }
        let schema = Schema {
            family: family.name,
            constructor: constructor.name,
            universe,
            target,
        };
        let read = |id| project(arena, id);
        let field_arity = schema
            .formation(&read, family.ty, constructor.ty)
            .ok_or(Unsupported("structure formation or field"))?;
        schema
            .elimination(&read, field_arity, recursor.ty, arena.resolve(rule.rhs)?)
            .ok_or(Invalid("structure eliminator or rule"))?;
        recursor.recursor = Some(Recursor::Structure(StructureRecursor {
            family: family.name,
            constructor: constructor.name,
            field_arity,
        }));
        Ok(CheckedGroup::new(family, [constructor], recursor))
    }
}

impl CheckedGroup {
    pub(super) fn new(
        family: Signature,
        constructors: impl IntoIterator<Item = Signature>,
        recursor: Signature,
    ) -> Self {
        let members = once(family).chain(constructors).chain(once(recursor));
        Self(members.collect())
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

    fn signature(name: u32) -> Signature {
        Signature {
            name: NameId(name),
            params: Vec::new(),
            ty: Arena::default().push(0, Expr::Sort(LevelId::ZERO)).unwrap(),
            recursor: None,
            body: None,
            inductive: None,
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
