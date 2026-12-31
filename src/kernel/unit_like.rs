use super::CheckError::{self, Unsupported};

#[cfg(kani)]
#[path = "unit_like/proofs.rs"]
mod proofs;

pub(crate) enum Head {
    Proposition,
    Product,
    Data {
        constructors: usize,
        indexed: bool,
        eta: bool,
        fields: usize,
    },
}

pub(crate) trait CheckedTypes: Sized {
    type Ty: Copy;

    fn head(&mut self, ty: Self::Ty) -> Result<Head, CheckError>;
    fn field(&mut self, ty: Self::Ty, index: usize) -> Result<(Self, Self::Ty), CheckError>;
    fn codomain(&mut self, ty: Self::Ty) -> Result<(Self, Self::Ty), CheckError>;
}

pub(crate) fn is_unit_like<C: CheckedTypes>(ctx: &mut C, ty: C::Ty) -> Result<bool, CheckError> {
    visit(ctx, ty, &mut 128)
}

fn visit<C: CheckedTypes>(ctx: &mut C, ty: C::Ty, fuel: &mut usize) -> Result<bool, CheckError> {
    *fuel = fuel
        .checked_sub(1)
        .ok_or(Unsupported("unit-like traversal limit"))?;
    match ctx.head(ty)? {
        Head::Proposition => Ok(true),
        Head::Product => {
            let (mut child, result) = ctx.codomain(ty)?;
            visit(&mut child, result, fuel)
        }
        Head::Data { indexed: true, .. } => Err(Unsupported("indexed unit-like type")),
        Head::Data {
            constructors: 1,
            eta: true,
            fields,
            ..
        } => {
            let mut unique = true;
            for index in 0..fields {
                let (mut child, field) = ctx.field(ty, index)?;
                unique &= visit(&mut child, field, fuel)?;
            }
            Ok(unique)
        }
        Head::Data { .. } => Ok(false),
    }
}
