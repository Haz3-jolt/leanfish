use super::CheckError::{self, Invalid};
use super::decision::{CheckedTypes, Head, is_unit_like};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Data {
        constructors: usize,
        indexed: bool,
        eta: bool,
        fields: &'static [Ty],
    },
    Pi(&'static Ty, &'static Ty),
    Tag(usize),
    Refl(usize),
}

use Ty::*;

pub const fn record(fields: &'static [Ty]) -> Ty {
    Data {
        constructors: 1,
        indexed: false,
        eta: true,
        fields,
    }
}

pub const UNIT: Ty = record(&[]);
pub const BOOL: Ty = Data {
    constructors: 2,
    indexed: false,
    eta: false,
    fields: &[],
};
pub const INDEXED: Ty = Data {
    constructors: 1,
    indexed: true,
    eta: false,
    fields: &[],
};
pub const NO_ETA: Ty = Data {
    constructors: 1,
    indexed: false,
    eta: false,
    fields: &[UNIT],
};
pub const CERTIFIED: Ty = record(&[record(&[UNIT]), Refl(0)]);
pub const DEPENDENT: Ty = Pi(&BOOL, &Tag(0));

#[derive(Clone, Default)]
pub struct Scope(pub Vec<Ty>);

impl CheckedTypes for Scope {
    type Ty = Ty;

    fn head(&mut self, ty: Ty) -> Result<Head, CheckError> {
        let local = |index| {
            self.0
                .iter()
                .rev()
                .nth(index)
                .ok_or(Invalid("unbound local"))
        };
        match ty {
            Data {
                constructors,
                indexed,
                eta,
                fields,
            } => Ok(Head::Data {
                constructors,
                indexed,
                eta,
                fields: fields.len(),
            }),
            Pi(..) => Ok(Head::Product),
            Tag(index) if *local(index)? == BOOL => self.head(UNIT),
            Tag(_) => Err(Invalid("Tag expects Bool")),
            Refl(index) => {
                local(index)?;
                Ok(Head::Proposition)
            }
        }
    }

    fn field(&mut self, ty: Ty, index: usize) -> Result<(Self, Ty), CheckError> {
        let Data { fields, .. } = ty else {
            unreachable!()
        };
        let mut child = self.clone();
        child.0.extend_from_slice(&fields[..index]);
        Ok((child, fields[index]))
    }

    fn codomain(&mut self, ty: Ty) -> Result<(Self, Ty), CheckError> {
        let Pi(domain, body) = ty else { unreachable!() };
        let mut child = self.clone();
        child.0.push(*domain);
        Ok((child, *body))
    }
}

pub fn compare(locals: &[Ty], left: usize, right: usize) -> Result<bool, CheckError> {
    let infer = |index| locals.get(index).copied().ok_or(Invalid("unbound term"));
    let ty = infer(left)?;
    if ty != infer(right)? {
        return Err(Invalid("different types"));
    }
    Ok(is_unit_like(&mut Scope(locals.to_vec()), ty)? || left == right)
}
