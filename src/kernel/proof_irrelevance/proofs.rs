use super::{Conversion, proof_irrelevance};
use crate::CheckError::{self, Unsupported};
use crate::context::BinderType::{self, Sort, Var};
use crate::kernel::{infer_variable, type_universe};

#[derive(kani::Arbitrary)]
struct Premises {
    sorts: [usize; 2],
    normal_forms: [usize; 2],
    blocked: u8,
}

impl Conversion for Premises {
    type Term = bool;
    type Ty = usize;

    fn infer(&mut self, term: bool) -> Result<usize, CheckError> {
        if self.blocked == u8::from(term) {
            return Err(Unsupported("inference"));
        }
        Ok(usize::from(term))
    }

    fn is_prop(&mut self, ty: &usize) -> Result<bool, CheckError> {
        if self.blocked as usize == 2 + ty {
            return Err(Unsupported("sort"));
        }
        Ok(self.sorts[*ty] == 0)
    }

    fn convertible(&mut self, left: &usize, right: &usize) -> Result<bool, CheckError> {
        assert_eq!((*left, *right), (0, 1));
        assert!(self.sorts[0] == 0 && self.sorts[1] == 0);
        if self.blocked == 4 {
            return Err(Unsupported("conversion"));
        }
        Ok(self.normal_forms[*left] == self.normal_forms[*right])
    }
}

#[kani::proof]
fn conversion_premises() {
    let mut context: Premises = kani::any();
    let result = proof_irrelevance(&mut context, false, true);
    let both_props = context.sorts[0] == 0 && context.sorts[1] == 0;
    if context.blocked < 4 || (context.blocked == 4 && both_props) {
        kani::cover!(context.blocked == 4);
        assert!(matches!(result, Err(Unsupported(_))));
    } else {
        let same = context.normal_forms[0] == context.normal_forms[1];
        kani::cover!(both_props && same);
        kani::cover!(both_props && !same);
        assert_eq!(result, Ok(both_props && same));
    }
}

impl Conversion for [BinderType; 6] {
    type Term = usize;
    type Ty = BinderType;

    fn infer(&mut self, term: usize) -> Result<BinderType, CheckError> {
        infer_variable(self, term)
    }

    fn is_prop(&mut self, ty: &BinderType) -> Result<bool, CheckError> {
        match *ty {
            Sort(_) => Ok(false),
            Var(index) => Ok(type_universe(self, index)? == 0),
        }
    }

    fn convertible(&mut self, left: &BinderType, right: &BinderType) -> Result<bool, CheckError> {
        Ok(left == right)
    }
}

#[kani::proof]
fn lifted_proof_variables() {
    fn proposition_slot(context: &[BinderType; 6], index: usize) -> Option<usize> {
        let binder = 5usize.checked_sub(index)?;
        let Var(offset) = context[binder] else {
            return None;
        };
        let slot = binder.checked_sub(1)?.checked_sub(offset)?;
        (context[slot] == Sort(0)).then_some(slot)
    }

    let mut context: [BinderType; 6] = kani::any();
    let left: usize = kani::any();
    let right: usize = kani::any();
    let first = proposition_slot(&context, left);
    let second = proposition_slot(&context, right);
    let result = proof_irrelevance(&mut context, left, right);
    kani::cover!(left == 0 && right == 4 && result == Ok(true));
    kani::cover!(first.is_some() && second.is_some() && first != second && result == Ok(false));
    assert_eq!(result == Ok(true), first.is_some() && first == second);
}
