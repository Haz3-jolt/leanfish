use crate::CheckError;
use crate::level::{LevelId, Levels};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExprId(u32);

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, Eq, PartialEq)]
pub enum Expr {
    #[cfg(test)]
    Const {
        name: NameId,
        levels: Box<[LevelId]>,
    },
    Sort(LevelId),
    BVar(usize),
    Pi {
        domain: ExprId,
        body: ExprId,
    },
    Lam {
        domain: ExprId,
        body: ExprId,
    },
    App {
        function: ExprId,
        argument: ExprId,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct Theorem {
    pub name: NameId,
    pub params: Vec<NameId>,
    pub ty: ExprId,
    pub value: ExprId,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Signature {
    pub name: NameId,
    pub params: Vec<NameId>,
    pub ty: ExprId,
    #[cfg(test)]
    pub recursor: Option<Recursor>,
}

#[cfg(test)]
#[derive(Debug, Eq, PartialEq)]
pub struct Recursor {
    pub family: NameId,
    pub constructor: NameId,
    pub field_arity: usize,
}

#[derive(Default)]
pub struct Arena {
    expressions: Vec<Expr>,
    pub levels: Levels,
}

impl Arena {
    pub fn check_next(&self, index: u32) -> Result<(), CheckError> {
        if index as usize != self.expressions.len() {
            return Err(CheckError::Malformed("nonconsecutive expression index"));
        }
        Ok(())
    }

    pub fn push(&mut self, index: u32, expr: Expr) -> Result<ExprId, CheckError> {
        self.check_next(index)?;
        self.expressions.push(expr);
        Ok(ExprId(index))
    }

    pub fn resolve(&self, index: u32) -> Result<ExprId, CheckError> {
        if index as usize >= self.expressions.len() {
            return Err(CheckError::Malformed("unknown expression"));
        }
        Ok(ExprId(index))
    }

    pub fn get(&self, id: ExprId) -> &Expr {
        &self.expressions[id.0 as usize]
    }
}
