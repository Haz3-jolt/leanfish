use crate::CheckError::{self, Malformed, Unsupported};
use crate::export::CheckedNat;
use crate::term::{Expr, NameId};

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct Natural {
    pub value: Magnitude,
    pub family: NameId,
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Magnitude {
    Small(u32),
    Interned(u32),
}

fn append_digit(n: u32, digit: u8) -> Option<u32> {
    n.checked_mul(10)?.checked_add(u32::from(digit))
}

fn decimal(digits: &[u8]) -> Result<&[u8], CheckError> {
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return Err(Malformed("invalid natural literal"));
    }
    let first = digits.iter().position(|&digit| digit != b'0');
    Ok(&digits[first.unwrap_or(digits.len() - 1)..])
}

pub(crate) fn decode(
    digits: &[u8],
    nat: Option<&CheckedNat>,
    intern: impl FnOnce(&[u8]) -> u32,
) -> Result<Expr, CheckError> {
    let key = decimal(digits)?;
    let [family, zero, _] = nat
        .ok_or(Unsupported("unchecked natural type"))?
        .constants();
    if key == b"0" {
        return Ok(Expr::Const {
            name: zero,
            levels: Box::new([]),
        });
    }
    let value = match key
        .iter()
        .try_fold(0, |n, digit| append_digit(n, digit - b'0'))
    {
        Some(n) => Magnitude::Small(n),
        None => Magnitude::Interned(intern(key)),
    };
    Ok(Expr::Nat(Natural { value, family }))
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
    let parsed = decimal(digits);
    assert_eq!(parsed.is_ok(), valid);
    let Ok(canonical) = parsed else {
        kani::cover!(len == 4);
        return;
    };
    let checked: CheckedNat = kani::any();
    let available: bool = kani::any();
    let index: u32 = kani::any();
    let result = decode(digits, available.then_some(&checked), |key| {
        assert!(available && expected != 0 && key == canonical);
        index
    });
    match result {
        Ok(Expr::Const { name, levels }) => {
            assert!(available && expected == 0 && levels.is_empty());
            assert_eq!(name, checked.constants()[1]);
        }
        Ok(Expr::Nat(value)) => {
            assert!(available && expected != 0);
            assert_eq!(value.value, Magnitude::Small(u32::from(expected)));
            assert_eq!(value.family, checked.constants()[0]);
        }
        Err(Unsupported(_)) => assert!(!available),
        _ => unreachable!(),
    }
    assert!(!canonical.is_empty());
    assert!(canonical.len() == 1 || canonical[0] != b'0');
    let mut actual = 0u16;
    for &byte in canonical {
        assert!((48..=57).contains(&byte));
        actual = 10 * actual + u16::from(byte - 48);
    }
    assert_eq!(actual, expected);
    kani::cover!(!available && actual == 0);
    kani::cover!(available && len == 4 && actual == 0);
    kani::cover!(actual == 9999);
}

#[cfg(kani)]
#[kani::proof]
fn decimal_overflow() {
    let n: u32 = kani::any();
    let digit: u8 = kani::any();
    kani::assume(digit < 10);
    let exact = 10 * u64::from(n) + u64::from(digit);
    assert_eq!(append_digit(n, digit), u32::try_from(exact).ok());
    kani::cover!(exact == u64::from(u32::MAX));
    kani::cover!(exact == u64::from(u32::MAX) + 1);
}

impl Decimals {
    pub(crate) fn computed(&self, local: &mut Self, number: u64) -> Result<Magnitude, CheckError> {
        if let Ok(small) = u32::try_from(number) {
            return Ok(Magnitude::Small(small));
        }
        let digits = number.to_string();
        let key = digits.as_bytes();
        let index = match self.ids.get(key) {
            Some(&id) => id,
            None => local.intern(key, self.digits.len())?,
        };
        Ok(Magnitude::Interned(index))
    }
}

#[test]
#[ignore = "requires the supplied Mathlib prefix and integrated projection kernel"]
fn mathlib_literal_declarations() {
    use std::io::BufRead;
    let mut reader = std::io::stdin().lock();
    let mut prefix = String::new();
    for position in 1..=1462 {
        let start = prefix.len();
        assert_ne!(reader.read_line(&mut prefix).unwrap(), 0);
        let record: serde_json::Value = serde_json::from_str(&prefix[start..]).unwrap();
        match position {
            352 => assert_eq!(record["natVal"], "0"),
            1441 => assert_eq!(record["natVal"], "55296"),
            365 | 1462 => {
                assert!(record["def"].is_object());
                crate::check_export(prefix.as_bytes()).unwrap();
            }
            _ => (),
        }
    }
}
