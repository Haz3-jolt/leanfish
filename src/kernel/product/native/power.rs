use super::{Checked, Checker, Family, Id, NameId, NatHead, Node};
use crate::kernel::product::charge_visit;
use crate::natural::Natural;

#[cfg(kani)]
mod proofs;

#[derive(Clone, Copy)]
pub(super) struct Power {
    pub nat: Family,
    pub add: NameId,
    pub mul: NameId,
    pub name: NameId,
}

fn narrow_product(exact: u128, remaining: &mut usize) -> Checked<Option<u64>> {
    charge_visit(remaining)?;
    Ok(u64::try_from(exact).ok())
}

fn power(base: u64, exponent: u64, remaining: &mut usize) -> Checked<Option<u64>> {
    if exponent >= u64::from(u64::BITS) {
        return Ok(None);
    }
    let mut product = 1;
    for _ in 0..exponent {
        let exact = u128::from(product) * u128::from(base);
        let Some(next) = narrow_product(exact, remaining)? else {
            return Ok(None);
        };
        product = next;
    }
    Ok(Some(product))
}

fn eligible(name: NameId, expected: NameId, universes: usize, loose: [usize; 2]) -> bool {
    name == expected && universes == 0 && loose == [0, 0]
}

fn authorized(cached: &mut Option<bool>, check: impl FnOnce() -> Checked<bool>) -> Checked<bool> {
    if let Some(valid) = *cached {
        return Ok(valid);
    }
    let valid = check()?;
    *cached = Some(valid);
    Ok(valid)
}

fn check_equations(
    equations: [(Id, Id); 6],
    mut equal: impl FnMut(Id, Id) -> Checked<bool>,
) -> Checked<bool> {
    for (left, right) in equations {
        if !equal(left, right)? {
            return Ok(false);
        }
    }
    Ok(true)
}

impl Checker<'_> {
    fn authenticate_power(&mut self, op: Power, fuel: usize) -> Checked<bool> {
        if !matches!(&self.store.arena.nat, Some(nat)
            if nat.constants() == [op.nat.owner, op.nat.first, op.nat.second])
            || self.checked_family(op.nat, true).is_none()
        {
            return Ok(false);
        }
        let nat = self.monomorphic(op.nat.owner);
        let unary = self.store.intern(Node::Pi(nat, nat));
        let binary = self.store.intern(Node::Pi(nat, unary));
        for name in [op.add, op.mul, op.name] {
            let Some(decl) = self.store.declarations.get(&name) else {
                return Ok(false);
            };
            if decl.body.is_none()
                || !decl.params.is_empty()
                || decl.inductive.is_some()
                || decl.recursor.is_some()
                || self.instance(decl.ty, decl, 0)? != binary
            {
                return Ok(false);
            }
        }
        let zero = self.monomorphic(op.nat.first);
        let succ = self.monomorphic(op.nat.second);
        let [add, mul, pow] =
            [op.add, op.mul, op.name].map(|name| self.store.intern(Node::Definition(name, 0)));
        let base = self.store.intern(Node::Var(1));
        let index = self.store.intern(Node::Var(0));
        let mut apply = |function, arg| self.store.intern(Node::App(function, arg));
        let one = apply(succ, zero);
        let next = apply(succ, index);
        let sum = apply(add, base);
        let product = apply(mul, base);
        let power = apply(pow, base);
        let previous_sum = apply(sum, index);
        let previous_product = apply(product, index);
        let previous_power = apply(power, index);
        let increment = apply(add, previous_product);
        let scale = apply(mul, previous_power);
        let equations = [
            (apply(sum, zero), base),
            (apply(sum, next), apply(succ, previous_sum)),
            (apply(product, zero), zero),
            (apply(product, next), apply(increment, base)),
            (apply(power, zero), one),
            (apply(power, next), apply(scale, base)),
        ];
        let depth = self.context.len();
        self.context.extend([nat, nat]);
        let result = self.without_native(|checker| {
            check_equations(equations, |left, right| checker.defeq(left, right, fuel))
        });
        self.context.truncate(depth);
        result
    }

    fn power_operand(&mut self, term: Id, nat: Family, fuel: usize) -> Checked<Option<u64>> {
        let Some(NatHead::Digits(digits)) = self.nat_head(term, nat, fuel)? else {
            return Ok(None);
        };
        Ok(std::str::from_utf8(&digits)
            .ok()
            .and_then(|value| value.parse().ok()))
    }

    pub(super) fn reduce_power(
        &mut self,
        name: NameId,
        levels: usize,
        args: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let (Some(op), [base, exponent]) = (self.store.arena.native.power, args) else {
            return Ok(None);
        };
        let loose = [self.store.loose[*base], self.store.loose[*exponent]];
        if !eligible(name, op.name, self.store.levels[levels].len(), loose) {
            return Ok(None);
        }
        let mut cached = self.power_checked;
        let valid = authorized(&mut cached, || self.authenticate_power(op, fuel))?;
        self.power_checked = cached;
        if !valid {
            return Ok(None);
        }
        let Some(base) = self.power_operand(*base, op.nat, fuel)? else {
            return Ok(None);
        };
        let Some(exponent) = self.power_operand(*exponent, op.nat, fuel)? else {
            return Ok(None);
        };
        let Some(number) = power(base, exponent, &mut self.store.remaining)? else {
            return Ok(None);
        };
        if number == 0 {
            return Ok(Some(self.monomorphic(op.nat.first)));
        }
        Self::charge_digits(&mut self.store.remaining, 20)?;
        let value = self
            .store
            .arena
            .naturals
            .computed(&mut self.store.predecessors, number)?;
        Ok(Some(self.store.intern(Node::Nat(Natural {
            family: op.nat.owner,
            value,
        }))))
    }
}

#[test]
fn scoped_product_resource_bounds() {
    use crate::kernel::product::LIMIT;
    let mut remaining = 64;
    assert_eq!(power(2, u64::MAX, &mut remaining), Ok(None));
    assert_eq!(power(2, 64, &mut remaining), Ok(None));
    assert_eq!(power(2, 63, &mut remaining), Ok(Some(1 << 63)));
    assert_eq!(remaining, 1);
    assert_eq!(power(2, 32, &mut remaining), Err(LIMIT));
    assert_eq!(remaining, 0);
    assert_eq!(power(u64::MAX, 2, &mut 2), Ok(None));
    assert_eq!(power(u64::MAX, 0, &mut 0), Ok(Some(1)));
    assert_eq!(power(0, 0, &mut 0), Ok(Some(1)));
    assert_eq!(power(0, 3, &mut 3), Ok(Some(0)));
    let mut arena = crate::natural::Decimals::default();
    let mut local = crate::natural::Decimals::default();
    let index = arena.intern(b"4294967296", 0).unwrap();
    use crate::natural::Magnitude::{Interned, Small};
    assert_eq!(
        arena.computed(&mut local, (1 << 32) - 1),
        Ok(Small(u32::MAX))
    );
    assert_eq!(arena.computed(&mut local, 1 << 32), Ok(Interned(index)));
    let wide = arena.computed(&mut local, u64::MAX).unwrap();
    assert_eq!(arena.computed(&mut local, u64::MAX), Ok(wide));
    let Interned(slot) = wide else { panic!() };
    assert_ne!(slot, index);
    assert_eq!(arena.digits(&local, slot).unwrap(), b"18446744073709551615");
}
