use super::{Atom, CheckError, LIMIT};

pub(super) fn leq(left: &[Atom], right: &[Atom], budget: &mut usize) -> Result<bool, CheckError> {
    for &atom in left {
        *budget = budget.checked_sub(right.len() + 1).ok_or(LIMIT)?;
        if !right.iter().any(|candidate| candidate.dominates(atom)) {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn guarded_order() {
    fn arbitrary() -> (Atom, [u32; 2]) {
        let variable: u8 = kani::any();
        kani::assume(variable <= 2);
        let (mut atom, mut witness) = match variable {
            0 => (Atom::ONE, [0, 0]),
            1 => (Atom::parameter(1), [3, 0]),
            _ => (Atom::parameter(2), [0, 3]),
        };
        if kani::any() {
            atom = atom.successor().unwrap();
        }
        for (index, value) in witness.iter_mut().enumerate() {
            if kani::any() {
                atom = atom.when_positive(Atom::parameter(1 << index));
                *value = (*value).max(1);
            }
        }
        (atom, witness)
    }

    fn eval(atoms: &[Atom], values: [u32; 2]) -> u64 {
        let mut maximum = 0;
        for atom in atoms {
            maximum = maximum.max(atom.eval(values));
        }
        maximum
    }

    let (first, first_witness) = arbitrary();
    let (second, second_witness) = arbitrary();
    let left_len: usize = kani::any();
    let right_len: usize = kani::any();
    kani::assume(left_len <= 2 && right_len <= 2);
    let left = &[first, second][..left_len];
    let right = &[arbitrary().0, arbitrary().0][..right_len];
    let ordered = leq(left, right, &mut 6).unwrap();
    let values = kani::any();
    let lhs = eval(left, values);
    let rhs = eval(right, values);
    if ordered {
        assert!(lhs <= rhs);
    } else {
        assert!(
            eval(left, first_witness) > eval(right, first_witness)
                || eval(left, second_witness) > eval(right, second_witness)
        );
    }
    kani::cover!(ordered && left.is_empty() && right.is_empty());
    kani::cover!(!ordered && right.is_empty());
    kani::cover!(ordered && left_len == 2 && first.eval(values) == 0 && lhs > 0);
    kani::cover!(!ordered && right_len == 2 && lhs > rhs && rhs > 0);
}
