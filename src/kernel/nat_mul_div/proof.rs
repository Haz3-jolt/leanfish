use super::*;

type CanonicalNat = Natural<2>;
const HEAD: Head = Head { export: 1, name: 5 };

fn small<const DIGITS: usize>(op: NatOp, lhs: u8, rhs: u8) -> u8 {
    let digit = |value: u8| Natural::<DIGITS>::decimal(&[b'0' + value]).unwrap();
    let witness = ValidatedNatOp { head: HEAD, op };
    let result = dispatch(
        HEAD,
        Some(&witness),
        &[Some(&digit(lhs)), Some(&digit(rhs))],
    )
    .unwrap()
    .unwrap();
    let tens = result.digits.get(1).copied().unwrap_or(0);
    assert!(result.digits[0] < 10 && tens < 10);
    let value = result.digits[0] + tens * 10;
    assert!(result.len() == usize::from(value != 0) + usize::from(value >= 10));
    value
}

#[kani::proof]
#[kani::unwind(3)]
fn eligibility() {
    let head = Head {
        export: kani::any(),
        name: kani::any(),
    };
    let applicable: bool = kani::any();
    let witness = ValidatedNatOp {
        head: HEAD,
        op: if applicable { NatOp::Mul } else { NatOp::Add },
    };
    let present: bool = kani::any();
    let closed: bool = kani::any();
    let full: bool = kani::any();
    let args = [
        Some(&CanonicalNat::ZERO),
        closed.then_some(&CanonicalNat::ZERO),
    ];
    let outcome = dispatch(
        head,
        present.then_some(&witness),
        &args[..1 + usize::from(full)],
    );
    if !present || head != witness.head {
        kani::cover!(present && head.name == HEAD.name);
        kani::cover!(present && head.export == HEAD.export);
        kani::cover!(!present);
        assert!(matches!(outcome, Err(Unsupported(_))));
    } else if !closed || !full || !applicable {
        kani::cover!(applicable && full && !closed);
        kani::cover!(applicable && !full);
        kani::cover!(!applicable && closed && full);
        assert!(matches!(outcome, Ok(None)));
    } else {
        kani::cover!(true);
        assert!(outcome.unwrap().unwrap().len() == 0);
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn multiplication() {
    let lhs: u8 = kani::any();
    let rhs: u8 = kani::any();
    kani::assume(lhs <= 9 && rhs <= 9);
    let product = small::<2>(NatOp::Mul, lhs, rhs);
    kani::cover!(product == 0);
    kani::cover!(product == 81);
    assert!(product == lhs * rhs);
    let narrow = Natural::<1>::decimal(&[b'0' + lhs]).unwrap();
    let factor = Natural::<1>::decimal(&[b'0' + rhs]).unwrap();
    let witness = ValidatedNatOp {
        head: HEAD,
        op: NatOp::Mul,
    };
    let attempted = reduce(&witness, &narrow, &factor);
    if product >= 10 {
        kani::cover!(product == 10);
        assert!(matches!(attempted, Err(Unsupported(_))));
    } else {
        assert!(attempted.unwrap().unwrap().digits[0] == product);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn division() {
    let lhs: u8 = kani::any();
    let rhs: u8 = kani::any();
    kani::assume(lhs <= 9 && rhs <= 9);
    kani::assume(rhs == 0 || lhs < 4 * rhs);
    let quotient = small::<1>(NatOp::Div, lhs, rhs);
    let remainder = small::<1>(NatOp::Mod, lhs, rhs);
    if rhs == 0 {
        kani::cover!(lhs == 7);
        kani::cover!(lhs == 0);
        assert!(quotient == 0 && remainder == lhs);
    } else {
        kani::cover!(quotient == 3);
        kani::cover!(remainder != 0 && quotient != 0);
        assert!(remainder < rhs && quotient * rhs + remainder == lhs);
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn gcd() {
    let lhs: u8 = kani::any();
    let rhs: u8 = kani::any();
    kani::assume(lhs <= 3 && rhs <= 3);
    let result = small::<1>(NatOp::Gcd, lhs, rhs);
    kani::cover!(lhs == 0 && rhs == 0);
    kani::cover!(lhs == 2 && rhs == 3);
    kani::cover!(result == 3);
    if lhs == 0 && rhs == 0 {
        assert!(result == 0);
    } else {
        assert!(result > 0 && lhs % result == 0 && rhs % result == 0);
        for candidate in 1..=3 {
            if lhs % candidate == 0 && rhs % candidate == 0 {
                assert!(candidate <= result);
            }
        }
    }
}
