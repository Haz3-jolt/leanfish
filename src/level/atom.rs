type Mask = u128;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Atom {
    guard: Mask,
    variable: Mask,
    offset: u32,
}

impl Atom {
    pub const PARAMETERS: usize = Mask::BITS as usize;

    pub const ONE: Self = Self {
        guard: 0,
        variable: 0,
        offset: 1,
    };

    pub fn parameter(slot: usize) -> Self {
        let bit: Mask = 1 << slot;
        Self {
            guard: bit,
            variable: bit,
            offset: 0,
        }
    }

    pub fn successor(self) -> Option<Self> {
        Some(Self {
            offset: self.offset.checked_add(1)?,
            ..self
        })
    }

    pub fn when_positive(self, other: Self) -> Self {
        Self {
            guard: self.guard | other.guard,
            ..self
        }
    }

    pub fn dominates(self, other: Self) -> bool {
        if self.guard & !other.guard != 0 {
            return false;
        }
        if other.variable == 0 {
            let minimum = u64::from(self.offset) + u64::from(self.variable != 0);
            return minimum >= u64::from(other.offset);
        }
        self.variable == other.variable && self.offset >= other.offset
    }

    #[cfg(any(test, kani))]
    pub fn eval(self, values: [u32; 2]) -> u64 {
        let active = Mask::from(values[0] != 0) | (Mask::from(values[1] != 0) << 1);
        if self.guard & !active != 0 {
            return 0;
        }
        let base = match self.variable {
            0 => 0,
            1 => values[0],
            2 => values[1],
            _ => unreachable!(),
        };
        u64::from(base) + u64::from(self.offset)
    }
}

#[cfg(kani)]
#[kani::proof]
fn wide_parameter_rules() {
    let first: usize = kani::any();
    let second: usize = kani::any();
    let probe: usize = kani::any();
    kani::assume(first < Atom::PARAMETERS && second < Atom::PARAMETERS && probe < Atom::PARAMETERS);
    let left = Atom::parameter(first);
    let right = Atom::parameter(second);
    let guarded = left.when_positive(right);
    kani::cover!(first == 64 && second == 0 && probe == 64);
    kani::cover!(first == 99 && second == 127 && probe == 127);
    assert_eq!(left.variable >> probe & 1 != 0, probe == first);
    assert_eq!(left.guard, left.variable);
    assert_eq!(left.offset, 0);
    assert_eq!(left.dominates(right), first == second);
    assert_eq!(
        guarded.guard >> probe & 1 != 0,
        probe == first || probe == second
    );
    assert_eq!(guarded.variable, left.variable);
    assert_eq!(guarded.offset, 0);
    assert!(left.dominates(guarded));
    assert_eq!(guarded.dominates(left), first == second);
}

#[cfg(kani)]
#[kani::proof]
fn guarded_level_rules() {
    fn arbitrary() -> Atom {
        let guard: Mask = kani::any();
        let variable: Mask = kani::any();
        let offset: u32 = kani::any();
        kani::assume(guard < 4 && variable <= 2 && variable & !guard == 0);
        kani::assume(variable != 0 || offset > 0);
        Atom {
            guard,
            variable,
            offset,
        }
    }
    let left = arbitrary();
    let right = arbitrary();
    let values: [u32; 2] = kani::any();
    let lhs = left.eval(values);
    let rhs = right.eval(values);
    if left.dominates(right) {
        let guarded = right.when_positive(arbitrary());
        assert!(left.dominates(guarded));
        kani::cover!(guarded != right && left != right);
        kani::cover!(lhs > rhs && rhs > 0 && left.variable != right.variable);
        assert!(lhs >= rhs);
    }
    if let Some(next) = left.successor() {
        assert_eq!(Atom::ONE.eval(values).max(next.eval(values)), lhs + 1);
    } else {
        assert_eq!(left.offset, u32::MAX);
    }
    let result = left.when_positive(right).eval(values).max(rhs);
    kani::cover!(lhs > 0 && rhs == 0);
    kani::cover!(lhs > rhs && rhs > 0);
    assert_eq!(result, if rhs == 0 { 0 } else { lhs.max(rhs) });
}
