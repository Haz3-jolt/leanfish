use super::NatOp::*;
use super::*;

const HEAD: Head = Head { export: 1, name: 5 };
const DIGITS: usize = 256;
type CanonicalNat = Natural<DIGITS>;

fn compute(op: NatOp, lhs: &str, rhs: &str) -> Result<CanonicalNat, CheckError> {
    let witness = ValidatedNatOp { head: HEAD, op };
    let left = CanonicalNat::decimal(lhs.as_bytes())?;
    let right = CanonicalNat::decimal(rhs.as_bytes())?;
    Ok(dispatch(HEAD, Some(&witness), &[Some(&left), Some(&right)])?.unwrap())
}

fn check(op: NatOp, lhs: &str, rhs: &str, expected: &str) {
    let actual = compute(op, lhs, rhs).unwrap();
    assert_eq!(actual, CanonicalNat::decimal(expected.as_bytes()).unwrap());
}

#[test]
fn division_by_zero() {
    for dividend in ["0", "7", "18446744073709551616"] {
        check(Div, dividend, "0", "0");
    }
    assert_ne!(
        compute(Div, "7", "0").unwrap(),
        CanonicalNat::decimal(b"7").unwrap()
    );
}

#[test]
fn remainder_by_zero() {
    for dividend in ["0", "7", "18446744073709551616"] {
        check(Mod, dividend, "0", dividend);
    }
}

#[test]
fn euclidean_division() {
    for dividend in 0..=150 {
        for divisor in 1..=30 {
            let lhs = dividend.to_string();
            let rhs = divisor.to_string();
            check(Div, &lhs, &rhs, &(dividend / divisor).to_string());
            check(Mod, &lhs, &rhs, &(dividend % divisor).to_string());
        }
    }
    check(Div, "1000000", "999", "1001");
    check(Mod, "1000000", "999", "1");
}

const WIDE: &str = "18446744073709551616";
const SQUARE: &str = "340282366920938463463374607431768211456";

#[test]
fn exact_multiplication() {
    check(Mul, "0", WIDE, "0");
    check(Mul, WIDE, "1", WIDE);
    check(Mul, "999", "999", "998001");
    check(Mul, WIDE, WIDE, SQUARE);
    assert_ne!(compute(Mul, WIDE, WIDE).unwrap(), CanonicalNat::ZERO);
}

#[test]
fn exact_gcd() {
    for (lhs, rhs, result) in [
        ("0", "0", "0"),
        ("0", "7", "7"),
        ("7", "7", "7"),
        ("144", "89", "1"),
        ("48", "18", "6"),
    ] {
        check(Gcd, lhs, rhs, result);
        check(Gcd, rhs, lhs, result);
    }
}

#[test]
fn wide_operands_and_limits() {
    let max = "9".repeat(DIGITS);
    for op in [Mul, Div, Mod, Gcd] {
        assert!(matches!(
            compute(op, &format!("1{max}"), "0"),
            Err(CheckError::Unsupported(_))
        ));
    }
    check(Div, &max, "1", &max);
    check(Div, &max, &max, "1");
    check(Mod, &max, &max, "0");
    check(Mod, &max, "10", "9");
    check(Gcd, &max, "9", "9");
    check(Mul, &max, "0", "0");
    check(Mul, &max, "1", &max);
    assert_eq!(compute(Mul, &max, "2"), Err(LIMIT));
    assert!(matches!(
        compute(Mul, &max, &max),
        Err(CheckError::Unsupported(_))
    ));
    for malformed in ["", "01", "-1", "3a"] {
        assert!(compute(Mul, malformed, "0").is_err());
    }
}

#[test]
fn requires_verified_operation() {
    let one = CanonicalNat::decimal(b"1").unwrap();
    let two = CanonicalNat::decimal(b"2").unwrap();
    let addition = ValidatedNatOp {
        head: HEAD,
        op: Add,
    };
    assert_eq!(dispatch(HEAD, Some(&addition), &[Some(&one); 2]), Ok(None));
    for (op, rhs) in [(Mul, &one), (Div, &one), (Mod, &two), (Gcd, &one)] {
        let witness = ValidatedNatOp { head: HEAD, op };
        let args = [Some(&one), Some(rhs)];
        assert_eq!(dispatch(HEAD, Some(&witness), &args), Ok(Some(one.clone())));
        for head in [Head { export: 2, ..HEAD }, Head { name: 6, ..HEAD }] {
            for evidence in [None, Some(&witness)] {
                assert!(matches!(
                    dispatch(head, evidence, &args),
                    Err(Unsupported(_))
                ));
            }
        }
    }
}

#[test]
fn closed_operands_only() {
    let witness = ValidatedNatOp {
        head: HEAD,
        op: Mul,
    };
    let zero = Some(&CanonicalNat::ZERO);
    for args in [&[zero, None][..], &[None, zero], &[zero], &[zero; 3]] {
        assert_eq!(dispatch(HEAD, Some(&witness), args), Ok(None));
    }
}

#[test]
fn lean_claims() {
    for line in include_str!("../../../tests/fixtures/NatMulDiv.lean").lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        let ["example", ":", name, lhs, rhs, "=", answer, ":=", "rfl"] = fields.as_slice() else {
            panic!("unexpected fixture: {line}")
        };
        let op = match *name {
            "Nat.div" => Div,
            "Nat.mod" => Mod,
            "Nat.mul" => Mul,
            "Nat.gcd" => Gcd,
            _ => panic!("unexpected operation: {name}"),
        };
        check(op, lhs, rhs, answer);
        let wrong = if *answer == "0" { "7" } else { "0" };
        assert_ne!(
            compute(op, lhs, rhs).unwrap(),
            CanonicalNat::decimal(wrong.as_bytes()).unwrap()
        );
    }
}
