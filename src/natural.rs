use crate::CheckError::{self, Malformed, Unsupported};
use crate::export::CheckedNat;
use crate::term::NameId;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Natural(Box<[u8]>);

impl Natural {
    pub fn parse(digits: &[u8]) -> Result<Self, CheckError> {
        if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
            return Err(Malformed("invalid natural literal"));
        }
        let first = digits.iter().position(|&digit| digit != b'0');
        Ok(Self(digits[first.unwrap_or(digits.len() - 1)..].into()))
    }

    pub fn infer(&self, nat: Option<&CheckedNat>) -> Result<NameId, CheckError> {
        let [family, _, _] = nat
            .ok_or(Unsupported("unchecked natural type"))?
            .constants();
        Ok(family)
    }

    pub fn digits(&self) -> &[u8] {
        &self.0
    }
}

pub(crate) fn plus_equals(digits: &[u8], mut carry: usize, expected: &[u8]) -> bool {
    let mut actual = digits.iter().rev();
    for &digit in expected.iter().rev() {
        let next = actual.next().map_or(0, |byte| usize::from(byte - b'0')) + carry % 10;
        if usize::from(digit - b'0') != next % 10 {
            return false;
        }
        carry = carry / 10 + next / 10;
    }
    carry == 0 && actual.len() == 0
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
    let checked: CheckedNat = kani::any();
    let available: bool = kani::any();
    let result = value.infer(available.then_some(&checked));
    assert_eq!(result.ok(), available.then_some(checked.constants()[0]));
    let canonical = value.digits();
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
#[kani::unwind(5)]
fn constructor_offset() {
    fn numeral() -> ([u8; 3], usize, u16) {
        let digits: [u8; 3] = kani::any();
        let start: usize = kani::any();
        kani::assume(start < 3);
        kani::assume(start == 2 || digits[start] != b'0');
        let mut value = 0;
        for byte in &digits[start..] {
            kani::assume(byte.is_ascii_digit());
            value = value * 10 + u16::from(byte - b'0');
        }
        (digits, start, value)
    }
    let (left, from, value) = numeral();
    let (right, to, expected) = numeral();
    let steps: u8 = kani::any();
    let equal = plus_equals(&left[from..], usize::from(steps), &right[to..]);
    assert_eq!(equal, value + u16::from(steps) == expected);
    kani::cover!(equal && value == 99 && steps == 1);
    kani::cover!(!equal && value == 999 && steps > 0);
}

#[test]
#[ignore = "requires the frozen Mathlib export on stdin and integrated projection and inference support"]
fn mathlib_enclosing_declaration() {
    use std::io::BufRead;
    let mut reader = std::io::stdin().lock();
    let mut prefix = String::new();
    let mut next_expr = 0;
    for position in 1..=365 {
        let start = prefix.len();
        assert_ne!(reader.read_line(&mut prefix).unwrap(), 0);
        let record: serde_json::Value = serde_json::from_str(&prefix[start..]).unwrap();
        if let Some(index) = record.get("ie") {
            assert_eq!(index, next_expr);
            next_expr += 1;
        }
        match position {
            1..352 => assert!(record.get("natVal").is_none()),
            352 => {
                assert_eq!(record["natVal"], "0");
                assert_eq!(record["ie"], 253);
                crate::check_export(prefix.as_bytes()).expect("first literal masked or declined");
            }
            365 => {
                assert_eq!(record["def"]["name"], 67);
                crate::check_export(prefix.as_bytes()).expect("enclosing definition not checked");
            }
            _ => (),
        }
    }
}
