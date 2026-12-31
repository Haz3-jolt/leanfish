#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

use crate::CheckError;

pub(super) trait Conversion {
    type Term;
    type Ty;

    fn infer(&mut self, term: Self::Term) -> Result<Self::Ty, CheckError>;
    fn is_prop(&mut self, ty: &Self::Ty) -> Result<bool, CheckError>;
    fn convertible(&mut self, left: &Self::Ty, right: &Self::Ty) -> Result<bool, CheckError>;
}

pub(super) fn proof_irrelevance<Context: Conversion>(
    context: &mut Context,
    left: Context::Term,
    right: Context::Term,
) -> Result<bool, CheckError> {
    let left_ty = context.infer(left)?;
    let right_ty = context.infer(right)?;
    let left_prop = context.is_prop(&left_ty)?;
    let right_prop = context.is_prop(&right_ty)?;
    if !left_prop || !right_prop {
        return Ok(false);
    }
    context.convertible(&left_ty, &right_ty)
}
