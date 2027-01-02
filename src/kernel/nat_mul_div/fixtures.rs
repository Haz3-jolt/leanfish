#[derive(Clone, Copy)]
pub(super) enum NatOp {
    Add,
    Mul,
    Div,
    Mod,
    Gcd,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Head {
    pub export: u32,
    pub name: u32,
}

pub(super) struct ValidatedNatOp {
    pub head: Head,
    pub op: NatOp,
}

impl ValidatedNatOp {
    pub fn matches(&self, export: u32, name: u32) -> bool {
        self.head == Head { export, name }
    }

    pub fn op(&self) -> NatOp {
        self.op
    }
}
