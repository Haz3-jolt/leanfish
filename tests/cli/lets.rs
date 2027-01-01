use super::*;

pub(super) fn binding(index: u32, ty: u32, value: u32, body: u32) -> Value {
    json!({"ie":index,"letE":{"name":2,"nondep":false,"type":ty,"value":value,"body":body}})
}

fn sorts() -> String {
    append(
        primitives(),
        &[json!({"il":1,"succ":0}), json!({"ie":7,"sort":1})],
    )
}

#[test]
fn let_type() {
    for (annotation, category) in [(7, ""), (0, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binding(8, annotation, 0, 1),
                binder(9, "lam", 8, 5),
                theorem(1, 4, 9),
            ],
        );
        verdict(&input, category);
        verdict(
            &input.replace(r#""nondep":false"#, r#""nondep":true"#),
            category,
        );
    }
}

#[test]
fn let_type_dependent() {
    for (domain, category) in [(1, ""), (2, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binder(8, "lam", domain, 1),
                binder(9, "lam", 1, 8),
                binding(10, 7, 0, 9),
                theorem(1, 4, 10),
            ],
        );
        verdict(&input, category);
    }
}

#[test]
fn let_reduction() {
    for (body, category) in [(1, ""), (7, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binding(8, 7, 0, body),
                binder(9, "forallE", 8, 3),
                theorem(1, 9, 6),
            ],
        );
        verdict(&input, category);
    }
}

#[test]
fn let_shared_domain_and_goal() {
    for (value, category) in [(2, ""), (1, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binding(8, 7, 0, 1),
                binding(9, 0, value, 1),
                binder(10, "forallE", 1, 9),
                binder(11, "forallE", 8, 10),
                binder(12, "lam", 8, 5),
                theorem(1, 11, 12),
            ],
        );
        verdict(&input, category);
    }
}

#[test]
fn let_unused_value_and_scope() {
    for (ty, value, category) in [
        (7, 0, ""),
        (0, 0, "invalid"),
        (7, 1, "invalid"),
        (1, 0, "invalid"),
        (7, 6, "invalid"),
    ] {
        let input = append(&sorts(), &[binding(8, ty, value, 6), theorem(1, 4, 8)]);
        verdict(&input, category);
    }
}

#[test]
fn let_nested_proof() {
    for (value, category) in [(2, ""), (1, "invalid")] {
        let input = append(
            primitives(),
            &[
                binding(7, 1, value, 1),
                binding(8, 0, 2, 7),
                binder(9, "lam", 1, 8),
                binder(10, "lam", 0, 9),
                theorem(1, 4, 10),
            ],
        );
        verdict(&input, category);
    }
}

#[test]
fn let_application_scopes() {
    let input = append(
        primitives(),
        &[
            binding(7, 0, 2, 6),
            binding(8, 0, 2, 1),
            app(9, 7, 8),
            app(10, 9, 1),
            binder(11, "lam", 1, 10),
            binder(12, "lam", 0, 11),
            theorem(1, 4, 12),
        ],
    );
    verdict(&input, "");
    verdict(&input.replace(r#""arg":1"#, r#""arg":2"#), "invalid");
}

#[test]
fn proposition_arrow_cannot_capture_a_let() {
    let prefix = append(
        IDENTITY,
        &[
            json!({"ie":7,"bvar":2}),
            binder(8, "forallE", 2, 7),
            binder(9, "forallE", 3, 8),
            binder(10, "forallE", 0, 9),
            json!({"ie":11,"const":{"name":1,"us":[]}}),
            json!({"il":1,"succ":0}),
            json!({"ie":12,"sort":1}),
        ],
    );
    for (argument, expected) in [(3, ""), (13, "invalid")] {
        let prefix = if argument == 13 {
            append(&prefix, &[binding(13, 12, 0, 3)])
        } else {
            prefix.clone()
        };
        let next = if argument == 13 { 14 } else { 13 };
        let input = append(
            &prefix,
            &[
                app(next, 11, argument),
                binder(next + 1, "lam", 0, next),
                theorem(3, 10, next + 1),
            ],
        );
        verdict(&input, expected);
    }
    let prefix = append(&prefix, &[binder(13, "lam", 3, 1)]);
    for (body, expected) in [(13, ""), (14, "invalid")] {
        let prefix = if body == 14 {
            append(&prefix, &[binding(14, 12, 0, 13)])
        } else {
            prefix.clone()
        };
        let input = append(
            &prefix,
            &[binder(body + 1, "lam", 0, body), theorem(3, 10, body + 1)],
        );
        verdict(&input, expected);
    }
}

#[test]
fn let_stream_validation() {
    let record = binding(7, 0, 2, 1);
    let valid = append(IDENTITY, std::slice::from_ref(&record));
    assert_eq!(
        verdict(&valid, "unsupported"),
        "unsupported: unchecked let\n"
    );
    verdict(&format!("{valid}{{"), "malformed");
    for field in ["name", "type", "value", "body", "nondep", "extra"] {
        let mut bad = record.clone();
        bad["letE"][field] = json!(7);
        verdict(&append(IDENTITY, &[bad]), "malformed");
    }
    verdict(&valid.replace(r#""nondep":false,"#, ""), "malformed");
    verdict(&valid.replace("false", "true"), "unsupported");
    verdict(
        &valid.replace(r#""letE":{"body":1"#, r#""letE":{"body":1,"body":1"#),
        "malformed",
    );
}
