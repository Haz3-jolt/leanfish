mod schema;

use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::{Level, LevelId};
use crate::term::{Arena, Signature};
pub(crate) use schema::{Candidate, Eliminator, Flags};
use schema::{Error, Term, Terms};

fn project(arena: &Arena, index: u32) -> Result<Term, Error> {
    use crate::term::Expr::*;
    let level = |id| match arena.levels.get(id) {
        Some(Level::Param(name)) => Ok(name.0),
        None if id == LevelId::ZERO => Ok(0),
        _ => Err(Error::Unsupported),
    };
    Ok(
        match *arena.get(arena.resolve(index).map_err(|_| Error::Invalid)?) {
            Nat(_) | Text(_) => return Err(Error::Unsupported),
            Sort(id) => Term::Sort(level(id)?),
            BVar(index) => Term::Var(index as u32),
            Const { name, ref levels } => match &**levels {
                [source] => Term::Const(name.0, level(*source)?),
                [target, source] => Term::Rec(name.0, level(*target)?, level(*source)?),
                _ => return Err(Error::Unsupported),
            },
            Pi { domain, body } => Term::Pi(domain.index(), body.index()),
            Lam { domain, body } => Term::Lam(domain.index(), body.index()),
            App { function, argument } => Term::App(function.index(), argument.index()),
            Let { .. } | Proj { .. } => return Err(Error::Unsupported),
        },
    )
}

impl From<&Signature> for schema::Signature {
    fn from(member: &Signature) -> Self {
        Self {
            name: member.name.0,
            params: member.params.iter().map(|param| param.0).collect(),
            ty: member.ty.index(),
        }
    }
}

impl Candidate {
    pub fn check(&self, arena: &Arena) -> Result<Eliminator, CheckError> {
        self.validate(Terms(&|id| project(arena, id)))
            .map_err(|error| match error {
                Error::Unsupported => Unsupported("inductive semantics"),
                Error::Invalid => Invalid("indexed constructor, elimination or rule"),
            })
    }
}
