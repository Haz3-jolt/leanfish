use crate::CheckError;
use crate::level::{LevelId, Levels};

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NameId(pub u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExprId(u32);

impl ExprId {
    pub fn index(self) -> u32 {
        self.0
    }
}

#[cfg(kani)]
pub(crate) fn model_expr_id(index: u32) -> ExprId {
    ExprId(index)
}

#[cfg(kani)]
pub(crate) fn model_index(id: ExprId) -> usize {
    id.0 as usize
}

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, Eq, PartialEq)]
pub enum Expr {
    Sort(LevelId),
    BVar(usize),
    Const {
        name: NameId,
        levels: Box<[LevelId]>,
    },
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
    Let {
        ty: ExprId,
        value: ExprId,
        body: ExprId,
    },
    Proj {
        owner: NameId,
        index: usize,
        receiver: ExprId,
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
    pub recursor: Option<Recursor>,
    pub body: Option<ExprId>,
    pub inductive: Option<Box<InductiveInfo>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveInfo {
    pub family: NameId,
    pub num_params: usize,
    pub num_indices: usize,
    pub num_motives: usize,
    pub num_minors: usize,
    pub has_projections: bool,
    pub has_eta: bool,
    pub k: bool,
    pub constructors: Vec<ConstructorInfo>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstructorInfo {
    pub name: NameId,
    pub num_fields: usize,
    pub rhs: Option<ExprId>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Recursor {
    Structure(StructureRecursor),
    GeneralStructure,
    Direct,
    Indexed(crate::indexed::Eliminator),
    Enumeration(EnumerationRecursor),
}

#[derive(Debug, Eq, PartialEq)]
pub struct StructureRecursor {
    pub family: NameId,
    pub constructor: NameId,
    pub field_arity: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub struct EnumerationRecursor {
    pub family: NameId,
    pub constructors: Box<[NameId]>,
}

#[derive(Default)]
pub struct Arena {
    expressions: Vec<Expr>,
    pending: Vec<(u32, std::cell::Cell<bool>)>,
    pub levels: Levels,
}

impl Arena {
    #[cfg(kani)]
    pub(crate) fn model(expressions: Vec<Expr>) -> Self {
        Self {
            expressions,
            ..Self::default()
        }
    }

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

    pub fn push_pending(&mut self, index: u32, expr: Expr) -> Result<ExprId, CheckError> {
        let id = self.push(index, expr)?;
        self.pending.push((index, std::cell::Cell::new(true)));
        Ok(id)
    }

    pub fn checked(&self, id: ExprId) {
        if let Ok(index) = self.pending.binary_search_by_key(&id.0, |entry| entry.0) {
            self.pending[index].1.set(false);
        }
    }

    pub fn has_pending(&self) -> bool {
        self.pending.iter().any(|(_, pending)| pending.get())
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
