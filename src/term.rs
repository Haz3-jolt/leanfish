use crate::CheckError;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NameId(pub u32);

pub struct LevelId;

impl LevelId {
    pub fn zero(index: u32) -> Result<Self, CheckError> {
        match index {
            0 => Ok(Self),
            _ => Err(CheckError::Malformed("unknown level")),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExprId(u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Expr {
    Prop,
    BVar(usize),
    Pi { domain: ExprId, body: ExprId },
    Lam { domain: ExprId, body: ExprId },
    App { function: ExprId, argument: ExprId },
}

#[derive(Debug, Eq, PartialEq)]
pub struct Theorem {
    pub name: NameId,
    pub ty: ExprId,
    pub value: ExprId,
}

#[derive(Default)]
pub struct Arena(Vec<Expr>);

impl Arena {
    pub fn check_next(&self, index: u32) -> Result<(), CheckError> {
        if index as usize != self.0.len() {
            return Err(CheckError::Malformed("nonconsecutive expression index"));
        }
        Ok(())
    }

    pub fn push(&mut self, index: u32, expr: Expr) -> Result<ExprId, CheckError> {
        self.check_next(index)?;
        self.0.push(expr);
        Ok(ExprId(index))
    }

    pub fn resolve(&self, index: u32) -> Result<ExprId, CheckError> {
        if index as usize >= self.0.len() {
            return Err(CheckError::Malformed("unknown expression"));
        }
        Ok(ExprId(index))
    }

    pub fn get(&self, id: ExprId) -> &Expr {
        &self.0[id.0 as usize]
    }
}
