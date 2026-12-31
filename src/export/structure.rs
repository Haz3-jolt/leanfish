use super::{Arena, DeclRefs, Decoder, Expr, ExprId, Inductive, Level, LevelId, NameId, Object};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::term::{Recursor, Signature};
use std::io::BufRead;

mod schema;
use schema::{Node, Schema};

#[derive(Debug, Eq, PartialEq)]
pub struct CheckedGroup([Signature; 3]);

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
    })
}

impl Inductive {
    pub(super) fn check_semantics(
        &self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<CheckedGroup, CheckError> {
        let ([Object(owner)], [Object(ctor)], [Object(rec)]) =
            (&*self.types, &*self.ctors, &*self.recs)
        else {
            return Err(Unsupported("group size"));
        };
        if owner.num_params != 1 || owner.num_indices != 0 || ctor.num_fields != 1 {
            return Err(Unsupported("structure shape"));
        }
        if [
            owner.is_unsafe,
            ctor.is_unsafe,
            rec.is_unsafe,
            owner.is_rec,
            owner.is_impredicative,
            owner.is_k,
            rec.k,
        ] != [Some(false); 7]
            || !owner.has_large_elim
        {
            return Err(Unsupported("structure elimination mode"));
        }
        let [Object(rule)] = &*rec.rules else {
            return Err(Unsupported("rule count"));
        };
        let signature = |decl: &DeclRefs| -> Result<_, CheckError> {
            Ok(Signature {
                name: decoder.name(decl.name)?,
                params: decl
                    .level_params
                    .iter()
                    .map(|&id| decoder.name(id))
                    .collect::<Result<_, _>>()?,
                ty: arena.resolve(decl.r#type)?,
                recursor: None,
            })
        };
        let family = signature(&owner.decl)?;
        let constructor = signature(&ctor.decl)?;
        let mut recursor = signature(&rec.decl)?;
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
        recursor.recursor = Some(Recursor {
            family: family.name,
            constructor: constructor.name,
            field_arity,
        });
        Ok(CheckedGroup([family, constructor, recursor]))
    }
}

impl CheckedGroup {
    pub fn publish(self, declarations: &mut Declarations) -> Result<(), CheckError> {
        if self
            .0
            .iter()
            .any(|member| declarations.contains_key(&member.name))
        {
            return Err(Invalid("duplicate declaration name"));
        }
        declarations.extend(self.0.map(|member| (member.name, member)));
        Ok(())
    }
}
