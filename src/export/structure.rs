use super::{Arena, Decoder, Expr, ExprId, Inductive, Level, LevelId, NameId, Object};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::term::{ConstructorInfo, InductiveInfo, Recursor, Signature, StructureRecursor};
use std::collections::HashSet;
use std::io::BufRead;
use std::iter::once;

mod formation;
#[cfg(kani)]
mod proofs;
mod schema;
mod singleton;
use schema::{Mismatch, Node, Schema};

#[derive(Debug, Eq, PartialEq)]
pub struct CheckedGroup(Vec<Signature>);

fn project(arena: &Arena, params: &[NameId], id: ExprId) -> Result<Node<NameId, ExprId>, Mismatch> {
    let param = |level| match arena.levels.get(level) {
        Some(Level::Param(name)) => Ok(name),
        _ => Err(Mismatch::Conversion),
    };
    Ok(match *arena.get(id) {
        Expr::Sort(level) => Node::Sort(param(level)?),
        Expr::Const { name, ref levels } => schema::constant(name, params, levels, param)?,
        Expr::BVar(index) => Node::Var(index),
        Expr::Proj { .. } | Expr::Let { .. } => return Err(Mismatch::Conversion),
        Expr::Pi { domain, body } => Node::Pi(domain, body),
        Expr::Lam { domain, body } => Node::Lam(domain, body),
        Expr::App { function, argument } => Node::App(function, argument),
    })
}

fn annotation(arena: &Arena, expected: &Expr, actual: &Expr, lift: usize) -> Result<(), Mismatch> {
    if lift == 0 {
        if expected == actual
            || matches!(*expected, Expr::App { argument, .. } if arena.get(argument) == actual)
        {
            return Ok(());
        }
        return Err(match actual {
            Expr::Pi { .. } | Expr::Lam { .. } => Mismatch::Invalid,
            _ => Mismatch::Conversion,
        });
    }
    let mut pending = Vec::new();
    let mut pair = (expected, actual);
    loop {
        match pair {
            (Expr::BVar(index), Expr::BVar(observed)) => {
                if index.checked_add(lift) != Some(*observed) {
                    return Err(Mismatch::Invalid);
                }
            }
            (
                Expr::Pi { domain, body },
                Expr::Pi {
                    domain: input,
                    body: output,
                },
            )
            | (
                Expr::App {
                    function: domain,
                    argument: body,
                },
                Expr::App {
                    function: input,
                    argument: output,
                },
            ) => {
                pending.push((*domain, *input));
                pair = (arena.get(*body), arena.get(*output));
                continue;
            }
            (left, right) if left == right => {}
            _ => return Err(Mismatch::Conversion),
        }
        let Some((left, right)) = pending.pop() else {
            return Ok(());
        };
        pair = (arena.get(left), arena.get(right));
    }
}

impl Inductive {
    pub(super) fn check_semantics(
        self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
        declarations: &Declarations,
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
        if owner.num_params == 0 && owner.num_indices == 0 && ctor.num_fields == 0 {
            return singleton::check(owner, ctor, rec, decoder, arena);
        }
        if owner.num_indices != 0 || ctor.num_fields == 0 || rec.rules.is_empty() {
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
        if owner.has_eta && !owner.has_projections {
            return Err(Invalid("structure eta requires projections"));
        }
        let mut family = owner.decl.signature(decoder, arena)?;
        let constructor = ctor.decl.signature(decoder, arena)?;
        let mut recursor = rec.decl.signature(decoder, arena)?;
        let telescope = formation::check(arena, declarations, &family, &constructor)?;
        let target = decoder
            .recursor_target(&family.params, &recursor.params, true)?
            .ok_or(Invalid("missing elimination universe"))?;
        let schema = Schema {
            family: family.name,
            constructor: constructor.name,
            target,
            parameters: &telescope.parameters,
            fields: &telescope.fields,
        };
        let read = |id| project(arena, &family.params, id);
        schema
            .instance(&read, telescope.output, family.name, schema.fields.len())
            .map_err(|error| match error {
                Mismatch::Conversion => formation::OUTSIDE,
                Mismatch::Invalid => Invalid("structure constructor result"),
            })?;
        schema
            .elimination(
                &read,
                |expected, actual, lift| {
                    annotation(arena, arena.get(expected), arena.get(actual), lift)
                },
                recursor.ty,
                arena.resolve(rule.rhs)?,
            )
            .map_err(|error| match error {
                Mismatch::Conversion => Unsupported("structure conversion"),
                Mismatch::Invalid => Invalid("structure eliminator or rule"),
            })?;
        family.inductive = Some(Box::new(InductiveInfo {
            family: family.name,
            num_params: schema.parameters.len(),
            num_indices: 0,
            has_projections: owner.has_projections,
            constructors: vec![ConstructorInfo {
                name: constructor.name,
                num_fields: schema.fields.len(),
            }],
        }));
        let unary = match arena.levels.get(telescope.result) {
            Some(Level::Succ(base)) => match family.params.as_slice() {
                [] => base == LevelId::ZERO,
                [param] => {
                    matches!(arena.levels.get(base), Some(Level::Param(name)) if name == *param)
                }
                _ => false,
            },
            _ => false,
        };
        recursor.recursor = Some(
            if let ([parameter], [field]) = (schema.parameters, schema.fields)
                && unary
                && arena.get(*parameter) == &Expr::Sort(telescope.result)
                && let Some(field_arity) = schema::field(&|id| read(id).ok(), *field, 0)
            {
                Recursor::Structure(StructureRecursor {
                    family: family.name,
                    constructor: constructor.name,
                    field_arity,
                })
            } else {
                Recursor::GeneralStructure
            },
        );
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

    pub fn publish(self, arena: &Arena, declarations: &mut Declarations) -> Result<(), CheckError> {
        let mut names = HashSet::with_capacity(self.0.len());
        for member in &self.0 {
            if !names.insert(member.name) || declarations.contains_key(&member.name) {
                return Err(Invalid("duplicate declaration name"));
            }
        }
        let mut families = Declarations::with_capacity(self.0.len());
        for member in self.0 {
            let mut checker =
                crate::kernel::product::Checker::new(arena, declarations, &member.params)?;
            checker.families = Some(&families);
            checker.ensure_sort(member.ty)?;
            families.insert(member.name, member);
        }
        declarations.extend(families);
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
            body: None,
            inductive: None,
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
            let mut arena = Arena::default();
            arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
            group.publish(&arena, &mut declarations).unwrap();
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
            group.publish(&Arena::default(), &mut declarations),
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
            group.publish(&Arena::default(), &mut declarations),
            Err(Invalid("duplicate declaration name"))
        );
        assert_eq!(declarations.len(), 1);
        assert_eq!(declarations[&NameId(4)].params, [NameId(5)]);
    }
}
