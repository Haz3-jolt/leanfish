use super::*;

#[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
enum Leaf {
    EmptyRecord,
    Proof,
    Bit,
    Missing,
}

impl Leaf {
    fn head(self) -> Result<Head, CheckError> {
        match self {
            Self::Missing => Err(Unsupported("missing evidence")),
            Self::Proof => Ok(Head::Proposition),
            Self::EmptyRecord | Self::Bit => Ok(Head::Data {
                constructors: if self == Self::Bit { 2 } else { 1 },
                indexed: false,
                eta: self != Self::Bit,
                fields: 0,
            }),
        }
    }
}

#[derive(Clone, Copy, kani::Arbitrary)]
struct Structure {
    indexed: bool,
    constructors: u8,
    eta: bool,
    count: u8,
    first: Leaf,
    second: Leaf,
}

impl CheckedTypes for Structure {
    type Ty = Option<Leaf>;

    fn head(&mut self, ty: Self::Ty) -> Result<Head, CheckError> {
        match ty {
            Some(field) => field.head(),
            None => Ok(Head::Data {
                constructors: self.constructors.into(),
                indexed: self.indexed,
                eta: self.eta,
                fields: self.count.into(),
            }),
        }
    }

    fn field(&mut self, ty: Self::Ty, index: usize) -> Result<(Self, Self::Ty), CheckError> {
        assert!(ty.is_none() && index < usize::from(self.count));
        Ok((*self, Some([self.first, self.second][index])))
    }

    fn codomain(&mut self, _: Self::Ty) -> Result<(Self, Self::Ty), CheckError> {
        unreachable!()
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn unit_like_structure_rule() {
    let mut ctx: Structure = kani::any();
    kani::assume(ctx.count <= 2);
    let result = is_unit_like(&mut ctx, None);
    let eligible = ctx.constructors == 1 && ctx.eta;
    let has =
        |leaf| (ctx.count >= 1 && ctx.first == leaf) || (ctx.count == 2 && ctx.second == leaf);
    if ctx.indexed || (eligible && has(Leaf::Missing)) {
        assert!(matches!(result, Err(Unsupported(_))));
    } else {
        assert_eq!(result, Ok(eligible && !has(Leaf::Bit)));
    }
    kani::cover!(ctx.count == 0 && result == Ok(true));
    kani::cover!(
        ctx.count == 2 && has(Leaf::Proof) && has(Leaf::EmptyRecord) && result == Ok(true)
    );
    kani::cover!(
        eligible
            && ctx.count == 2
            && ctx.first == Leaf::Proof
            && ctx.second == Leaf::Bit
            && result == Ok(false)
    );
    kani::cover!(ctx.indexed && result.is_err());
    kani::cover!(!ctx.indexed && result.is_err());
}

#[derive(Clone, Copy)]
enum ProductTy {
    Pi,
    Family,
}

#[derive(Clone, Copy, kani::Arbitrary)]
struct Product {
    domain: Leaf,
    outer: Leaf,
    fresh: Leaf,
    use_outer: bool,
    opened: bool,
}

impl CheckedTypes for Product {
    type Ty = ProductTy;

    fn head(&mut self, ty: Self::Ty) -> Result<Head, CheckError> {
        match ty {
            ProductTy::Pi => Ok(Head::Product),
            ProductTy::Family => {
                assert!(self.opened);
                if self.use_outer {
                    self.outer
                } else {
                    self.fresh
                }
                .head()
            }
        }
    }

    fn field(&mut self, _: Self::Ty, _: usize) -> Result<(Self, Self::Ty), CheckError> {
        unreachable!()
    }

    fn codomain(&mut self, ty: Self::Ty) -> Result<(Self, Self::Ty), CheckError> {
        assert!(matches!(ty, ProductTy::Pi) && !self.opened);
        if self.domain == Leaf::Missing {
            return Err(Unsupported("binder"));
        }
        Ok((
            Self {
                opened: true,
                ..*self
            },
            ProductTy::Family,
        ))
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn unit_like_product_rule() {
    let mut ctx: Product = kani::any();
    ctx.opened = false;
    let result = is_unit_like(&mut ctx, ProductTy::Pi);
    assert!(!ctx.opened);
    let selected = [ctx.fresh, ctx.outer][usize::from(ctx.use_outer)];
    if ctx.domain == Leaf::Missing || selected == Leaf::Missing {
        assert!(matches!(result, Err(Unsupported(_))));
    } else {
        assert_eq!(
            result,
            Ok(matches!(selected, Leaf::Proof | Leaf::EmptyRecord))
        );
    }
    kani::cover!(
        !ctx.use_outer && ctx.domain == Leaf::Bit && ctx.outer == Leaf::Bit && result == Ok(true)
    );
    kani::cover!(
        ctx.use_outer
            && ctx.domain == Leaf::EmptyRecord
            && ctx.fresh == Leaf::Proof
            && result == Ok(false)
    );
    kani::cover!(ctx.domain == Leaf::Missing && result.is_err());
    kani::cover!(ctx.domain != Leaf::Missing && result.is_err());
}
