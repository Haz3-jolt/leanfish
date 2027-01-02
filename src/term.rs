use crate::CheckError;
use crate::level::{LevelId, Levels};
use std::cell::RefCell;
use std::collections::BTreeSet;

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

#[cfg_attr(test, derive(Clone))]
#[derive(Debug, Eq, PartialEq)]
pub enum Expr {
    Text(u32),
    Nat(crate::natural::Natural),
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
    pub inductive: Option<Box<InductiveInfo>>,
    pub body: Option<ExprId>,
    pub recursor: Option<Recursor>,
}

pub(crate) fn projection_field(
    owner: NameId,
    family: NameId,
    head: NameId,
    parameters: usize,
    arguments: usize,
    fields: usize,
    index: usize,
) -> Result<(), CheckError> {
    if owner != family || head != owner {
        return Err(CheckError::Invalid("projection receiver type mismatch"));
    }
    if arguments != parameters {
        return Err(CheckError::Unsupported("projection instance mismatch"));
    }
    if index >= fields {
        return Err(CheckError::Invalid("projection index out of range"));
    }
    Ok(())
}

impl Signature {
    // A family and its eliminator share checked metadata. Some eliminators
    // (including fieldless singletons) need no specialized adapter.
    pub(crate) fn recursor_info(&self) -> Option<&InductiveInfo> {
        self.inductive
            .as_deref()
            .filter(|info| info.family != self.name)
    }

    pub fn sort_identity_domain(&self, arena: &Arena) -> Option<LevelId> {
        if let Expr::Lam { domain, body } = *arena.get(self.body?)
            && let Expr::Sort(level) = *arena.get(domain)
            && arena.get(body) == &Expr::BVar(0)
        {
            Some(level)
        } else {
            None
        }
    }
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
    Direct,
    Indexed(crate::indexed::Eliminator),
    Enumeration(Box<EnumerationRecursor>),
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
    pub strings: Option<crate::export::string::CheckedStrings>,
    pub nat: Option<crate::export::CheckedNat>,
    pub naturals: crate::natural::Decimals,
    pub(crate) native: crate::kernel::product::native::Native,
    expressions: Vec<Expr>,
    pending: RefCell<BTreeSet<u32>>,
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
        self.pending.get_mut().insert(index);
        Ok(id)
    }

    pub fn checked(&self, id: ExprId) {
        self.pending.borrow_mut().remove(&id.0);
    }

    pub fn check_pending(&self) -> Result<(), CheckError> {
        match self.pending.borrow().first() {
            Some(&index) => Err(CheckError::Unsupported(match self.get(ExprId(index)) {
                Expr::Proj { .. } => "unchecked projection",
                _ => "unchecked let",
            })),
            None => Ok(()),
        }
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
