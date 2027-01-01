use super::{Checked, Id};

#[cfg(test)]
mod tests;

const MAX_BASE: [u64; 64] = {
    let mut limits = [u64::MAX; 64];
    let mut exponent = 2;
    while exponent < 64 {
        let mut fits = 1_u64;
        let mut exceeds = 1_u64 << 32;
        while exceeds - fits > 1 {
            let middle = fits + (exceeds - fits) / 2;
            if middle.checked_pow(exponent).is_some() {
                fits = middle;
            } else {
                exceeds = middle;
            }
        }
        assert!(fits.checked_pow(exponent).is_some());
        assert!((fits + 1).checked_pow(exponent).is_none());
        limits[exponent as usize] = fits;
        exponent += 1;
    }
    limits
};

pub(super) fn reduce(
    base: u64,
    exponent: u64,
    authenticate: impl FnOnce() -> Checked<bool>,
) -> Checked<Option<u64>> {
    guarded(base, exponent, authenticate, u64::checked_pow)
}

fn guarded(
    base: u64,
    exponent: u64,
    authenticate: impl FnOnce() -> Checked<bool>,
    compute: impl FnOnce(u64, u32) -> Option<u64>,
) -> Checked<Option<u64>> {
    if exponent >= 64 || base > MAX_BASE[exponent as usize] || !authenticate()? {
        return Ok(None);
    }
    Ok(compute(base, exponent as u32))
}

pub(super) struct Operations {
    pub zero: Id,
    pub succ: Id,
    pub add: Id,
    pub mul: Id,
    pub pow: Id,
}

impl Operations {
    pub(super) fn equations(
        self,
        base: Id,
        index: Id,
        mut apply: impl FnMut(Id, Id) -> Id,
    ) -> [(Id, Id); 6] {
        let one = apply(self.succ, self.zero);
        let next = apply(self.succ, index);
        let add = apply(self.add, base);
        let mul = apply(self.mul, base);
        let pow = apply(self.pow, base);
        let sum = apply(add, index);
        let product = apply(mul, index);
        let power = apply(pow, index);
        let increment = apply(self.add, product);
        let scale = apply(self.mul, power);
        [
            (apply(add, self.zero), base),
            (apply(add, next), apply(self.succ, sum)),
            (apply(mul, self.zero), self.zero),
            (apply(mul, next), apply(increment, base)),
            (apply(pow, self.zero), one),
            (apply(pow, next), apply(scale, base)),
        ]
    }
}

#[cfg(kani)]
#[kani::proof]
fn power_guard() {
    let base: u64 = kani::any();
    let exponent: u64 = kani::any();
    let fits = exponent < 64 && base <= MAX_BASE[exponent as usize];
    let valid: bool = kani::any();
    let value: u64 = kani::any();
    let authenticated = std::cell::Cell::new(false);
    let result = guarded(
        base,
        exponent,
        || {
            assert!(fits);
            authenticated.set(valid);
            Ok(valid)
        },
        |number, index| {
            assert!(fits && authenticated.get());
            assert_eq!((number, u64::from(index)), (base, exponent));
            Some(value)
        },
    );
    assert_eq!(result, Ok((fits && valid).then_some(value)));
    kani::cover!(base == 2 && exponent == 8_388_610);
    kani::cover!(base == 3 && exponent == 41);
    kani::cover!(base == 2 && exponent == 32 && result == Ok(Some(value)));
}
