#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Atom {
    guard: u64,
    variable: u64,
    offset: u32,
}

impl Atom {
    pub const ONE: Self = Self {
        guard: 0,
        variable: 0,
        offset: 1,
    };

    pub fn parameter(bit: u64) -> Self {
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
        let active = u64::from(values[0] != 0) | (u64::from(values[1] != 0) << 1);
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
fn guarded_level_rules() {
    fn arbitrary() -> Atom {
        let guard: u64 = kani::any();
        let variable: u64 = kani::any();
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
