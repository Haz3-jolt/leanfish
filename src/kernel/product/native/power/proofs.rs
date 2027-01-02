use super::*;
use crate::kernel::product::LIMIT;

#[kani::proof]
#[kani::unwind(17)]
fn authorization() {
    let name: NameId = kani::any();
    let expected: NameId = kani::any();
    let levels: usize = kani::any();
    let loose: [usize; 2] = kani::any();
    let permitted = eligible(name, expected, levels, loose);
    assert_eq!(
        !permitted,
        name != expected || levels > 0 || loose[0] > 0 || loose[1] > 0
    );
    let equations: [(Id, Id); 6] = kani::any();
    let available: bool = kani::any();
    let verified: bool = kani::any();
    let mut cached = None;
    let first = authorized(&mut cached, || {
        if !verified {
            return Ok(false);
        }
        check_equations(equations, |left, right| {
            available.then_some(left == right).ok_or(LIMIT)
        })
    });
    let all = equations.iter().all(|(left, right)| left == right);
    assert_eq!(first == Ok(true), verified && available && all);
    assert_eq!(first.is_err(), verified && !available);
    if let Ok(valid) = first {
        assert_eq!(cached, Some(valid));
        let repeated = authorized(&mut cached, || unreachable!());
        assert_eq!(repeated, first);
        kani::cover!(valid && permitted);
        kani::cover!(valid && !permitted && loose[1] > 0);
        kani::cover!(verified && available && !valid);
    } else {
        assert_eq!(cached, None);
    }
    kani::cover!(first.is_err());
}

#[kani::proof]
fn power_step() {
    let exact: u128 = kani::any();
    let visits: usize = kani::any();
    let mut remaining = visits;
    let result = narrow_product(exact, &mut remaining);
    if visits == 0 {
        let Err(crate::CheckError::Unsupported(msg)) = result else {
            panic!()
        };
        assert_eq!(msg.as_bytes(), b"scoped product limit");
        assert_eq!(remaining, 0);
        kani::cover!(true);
    } else {
        assert_eq!(remaining, visits - 1);
        match result.unwrap() {
            Some(value) => {
                assert_eq!(u128::from(value), exact);
                kani::cover!(value == 1 << 32);
            }
            None => {
                assert!(exact > u128::from(u64::MAX));
                kani::cover!(exact == 1 << 64);
            }
        }
    }
}

#[kani::proof]
#[kani::unwind(65)]
fn power_bounds() {
    let exponent: u64 = kani::any();
    let mut remaining = 63;
    let result = power(2, exponent, &mut remaining).unwrap();
    if exponent < 64 {
        assert_eq!(result, Some(1u64 << exponent));
        assert_eq!(remaining as u64, 63 - exponent);
        kani::cover!(exponent == 32);
        kani::cover!(exponent == 0);
    } else {
        assert!(result.is_none());
        assert_eq!(remaining, 63);
        kani::cover!(exponent == u64::MAX);
    }
}
