mod schema;

use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::level::{Level, LevelId};
use crate::term::{Arena, NameId, Recursor, Signature, Theorem};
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
            Sort(id) => Term::Sort(level(id)?),
            BVar(index) => Term::Var(index as u32),
            Let { .. } | Proj { .. } => return Err(Error::Unsupported),
            Const { name, ref levels } => match &**levels {
                [source] => Term::Const(name.0, level(*source)?),
                [target, source] => Term::Rec(name.0, level(*target)?, level(*source)?),
                _ => return Err(Error::Unsupported),
            },
            Pi { domain, body } => Term::Pi(domain.index(), body.index()),
            Lam { domain, body } => Term::Lam(domain.index(), body.index()),
            App { function, argument } => Term::App(function.index(), argument.index()),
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

pub fn computation(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
) -> Option<Result<(), CheckError>> {
    let terms = Terms(&|id| project(arena, id));
    let value = declaration.value.index();
    let name = NameId(terms.recursor(value)?);
    let Recursor::Indexed(eliminator) = declarations.get(&name)?.recursor.as_ref()? else {
        return None;
    };
    let probe = schema::Signature {
        name: declaration.name.0,
        params: declaration.params.iter().map(|param| param.0).collect(),
        ty: declaration.ty.index(),
    };
    Some(match eliminator.compute(terms, &probe, value) {
        Ok(_) => Ok(()),
        Err(Error::Unsupported) => Err(Unsupported("indexed computation")),
        Err(Error::Invalid) => Err(Invalid("indexed computation")),
    })
}
