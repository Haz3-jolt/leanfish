use super::*;

#[test]
fn open_equations_use_the_recursive_result_and_original_base() {
    let mut terms = ["0", "S", "+", "*", "^", "a", "n"]
        .map(String::from)
        .to_vec();
    let ops = Operations {
        zero: 0,
        succ: 1,
        add: 2,
        mul: 3,
        pow: 4,
    };
    let equations = ops.equations(5, 6, |function, argument| {
        terms.push(format!("({} {})", terms[function], terms[argument]));
        terms.len() - 1
    });
    assert_eq!(
        equations.map(|(left, right)| (terms[left].as_str(), terms[right].as_str())),
        [
            ("((+ a) 0)", "a"),
            ("((+ a) (S n))", "(S ((+ a) n))"),
            ("((* a) 0)", "0"),
            ("((* a) (S n))", "((+ ((* a) n)) a)"),
            ("((^ a) 0)", "(S 0)"),
            ("((^ a) (S n))", "((* ((^ a) n)) a)"),
        ]
    );
}

#[test]
fn zero_one_and_nontrivial_powers() {
    for (base, exponent, expected) in [
        (0, 0, 1),
        (0, 63, 0),
        (1, 63, 1),
        (u64::MAX, 0, 1),
        (u64::MAX, 1, u64::MAX),
        (2, 32, 4_294_967_296),
        (2, 63, 1 << 63),
        (3, 40, 12_157_665_459_056_928_801),
    ] {
        assert_eq!(reduce(base, exponent, || Ok(true)), Ok(Some(expected)));
        assert_eq!(reduce(base, exponent, || Ok(false)), Ok(None));
    }
}

#[test]
fn guard_precedes_equation_scratch_and_power() {
    for (base, exponent) in [
        (2, 8_388_610),
        (2, 64),
        (3, 41),
        (1 << 32, 2),
        (2, u64::MAX),
    ] {
        assert_eq!(
            guarded(
                base,
                exponent,
                || panic!("entered scratch"),
                |_, _| panic!("computed power")
            ),
            Ok(None)
        );
    }
}

#[test]
fn all_fixed_width_boundaries() {
    for exponent in 2..64 {
        let limit = MAX_BASE[exponent as usize];
        let reference = |base: u64| {
            (0..exponent).try_fold(1_u64, |acc, _| {
                u64::try_from(u128::from(acc) * u128::from(base)).ok()
            })
        };
        let expected = reference(limit).unwrap();
        assert_eq!(reduce(limit, exponent, || Ok(true)), Ok(Some(expected)));
        assert_eq!(reference(limit + 1), None);
        assert_eq!(reduce(limit + 1, exponent, || panic!()), Ok(None));
    }
}
