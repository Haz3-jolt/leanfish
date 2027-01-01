use super::*;

#[test]
fn nat_mul_div_acceptance_boundary() {
    for op in ["div", "mul", "mod", "gcd"] {
        let input = append(
            primitives(),
            &[
                json!({"in":4,"str":{"pre":0,"str":"Nat"}}),
                json!({"in":5,"str":{"pre":4,"str":op}}),
                json!({"ie":7,"const":{"name":5,"us":[]}}),
                json!({"ie":8,"natVal":"7"}),
                json!({"ie":9,"natVal":"0"}),
                app(10, 7, 8),
                app(11, 10, 9),
                theorem(1, 4, 11),
            ],
        );
        assert_eq!(
            verdict(&input, "unsupported").trim(),
            "unsupported: unchecked natural type"
        );
    }
}
