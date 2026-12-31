use super::NameId;
use crate::CheckError::{self, Malformed, Unsupported};

#[cfg(test)]
mod tests;

#[derive(Debug, Eq, PartialEq)]
pub(super) struct Natural<'digits>(&'digits [u8]);

pub(super) struct CheckedNat(NameId);

#[derive(Debug, Eq, PartialEq)]
pub(super) struct TypedNatural<'digits> {
    ty: NameId,
    value: Natural<'digits>,
}

impl<'digits> Natural<'digits> {
    pub(super) fn parse(digits: &'digits [u8]) -> Result<Self, CheckError> {
        if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
            return Err(Malformed("invalid natural literal"));
        }
        let first = digits.iter().position(|&digit| digit != b'0');
        Ok(Self(&digits[first.unwrap_or(digits.len() - 1)..]))
    }

    pub(super) fn infer(
        self,
        nat: Option<&CheckedNat>,
    ) -> Result<TypedNatural<'digits>, CheckError> {
        let ty = nat.ok_or(Unsupported("unchecked natural type"))?.0;
        Ok(TypedNatural { ty, value: self })
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn decimal_and_typing() {
    let input: [u8; 4] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= input.len());
    let digits = &input[..len];
    let mut valid = len != 0;
    let mut expected = 0u16;
    for &byte in digits {
        if (48..=57).contains(&byte) {
            expected = 10 * expected + u16::from(byte - 48);
        } else {
            valid = false;
        }
    }
    let parsed = Natural::parse(digits);
    assert_eq!(parsed.is_ok(), valid);
    let Ok(value) = parsed else {
        kani::cover!(len == 4);
        return;
    };
    let identity = NameId(kani::any());
    let checked = CheckedNat(identity);
    let available: bool = kani::any();
    let result = value.infer(available.then_some(&checked));
    assert_eq!(result.is_ok(), available);
    let Ok(typed) = result else {
        kani::cover!(expected == 0);
        return;
    };
    assert_eq!(typed.ty, identity);
    let canonical = typed.value.0;
    assert!(!canonical.is_empty());
    assert!(canonical.len() == 1 || canonical[0] != b'0');
    let mut actual = 0u16;
    for &byte in canonical {
        assert!((48..=57).contains(&byte));
        actual = 10 * actual + u16::from(byte - 48);
    }
    assert_eq!(actual, expected);
    kani::cover!(len == 4 && actual == 0);
    kani::cover!(actual == 9999);
}
