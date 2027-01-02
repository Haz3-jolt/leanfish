use super::{Shape, Shape::*, Universe::*, constant};

const NAT: Shape = constant("Nat");
const BYTE: Shape = constant("UInt8");
pub(super) const BYTE_LIST: Shape = Apply("List", &[Zero], &[BYTE]);
const NIL: Shape = Apply("List.nil", &[Zero], &[BYTE]);

macro_rules! number {
    ($value:literal) => {
        Apply(
            "OfNat.ofNat",
            &[Zero],
            &[NAT, Nat($value), Apply("instOfNatNat", &[], &[Nat($value)])],
        )
    };
}

macro_rules! binary {
    ($op:literal, $instance:literal, $base:literal, $left:expr, $right:literal) => {
        Apply(
            $op,
            &[Zero, Zero, Zero],
            &[
                NAT,
                NAT,
                NAT,
                Apply($instance, &[Zero], &[NAT, constant($base)]),
                $left,
                number!($right),
            ],
        )
    };
}

macro_rules! cons {
    ($value:expr, $tail:expr) => {
        Apply(
            "List.cons",
            &[Zero],
            &[BYTE, Apply("UInt8.ofNat", &[], &[$value]), $tail],
        )
    };
    ($source:expr, $modulus:literal, $prefix:literal, $tail:expr) => {
        cons!(
            binary!(
                "HAdd.hAdd",
                "instHAdd",
                "instAddNat",
                binary!("HMod.hMod", "instHMod", "Nat.instMod", $source, $modulus),
                $prefix
            ),
            $tail
        )
    };
}

macro_rules! branch {
    ($limit:literal, $then:expr, $else:expr) => {
        Apply(
            "ite",
            &[One],
            &[
                BYTE_LIST,
                Apply(
                    "LE.le",
                    &[Zero],
                    &[NAT, constant("instLENat"), Var(0), number!($limit)],
                ),
                Apply("Nat.decLe", &[], &[Var(0), number!($limit)]),
                $then,
                $else,
            ],
        )
    };
}

const DIV64: Shape = binary!("HDiv.hDiv", "instHDiv", "Nat.instDiv", Var(0), 64);
const DIV4096: Shape = binary!("HDiv.hDiv", "instHDiv", "Nat.instDiv", Var(0), 4096);
const DIV262144: Shape = binary!("HDiv.hDiv", "instHDiv", "Nat.instDiv", Var(0), 262144);
const LAST: Shape = cons!(Var(0), 0x40, 0x80, NIL);
const LAST_TWO: Shape = cons!(DIV64, 0x40, 0x80, LAST);
const LAST_THREE: Shape = cons!(DIV4096, 0x40, 0x80, LAST_TWO);
const TWO: Shape = cons!(DIV64, 0x20, 0xc0, LAST);
const THREE: Shape = cons!(DIV4096, 0x10, 0xe0, LAST_TWO);
const FOUR: Shape = cons!(DIV262144, 0x08, 0xf0, LAST_THREE);
const BRANCHES: Shape = branch!(
    0x7f,
    cons!(Var(0), NIL),
    branch!(0x7ff, TWO, branch!(0xffff, THREE, FOUR))
);
pub(super) const BODY: Shape = Lam(
    &constant("Char"),
    &Let(
        &NAT,
        &Apply("UInt32.toNat", &[], &[Apply("Char.val", &[], &[Var(0)])]),
        &BRANCHES,
    ),
);
