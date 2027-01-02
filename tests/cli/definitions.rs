use super::lets::binding;
use super::*;

pub(super) fn definition(name: u32, ty: u32, value: u32) -> Value {
    json!({"def":{"all":[name],"levelParams":[],"name":name,"type":ty,"value":value,
                  "safety":"safe","hints":"opaque"}})
}

fn sorts() -> String {
    append(
        primitives(),
        &[json!({"il":1,"succ":0}), json!({"ie":7,"sort":1})],
    )
}

#[test]
fn let_definitions() {
    for (annotation, expected) in [(7, ""), (0, "invalid")] {
        let input = append(
            &sorts(),
            &[binding(8, annotation, 0, 1), definition(1, 7, 8)],
        );
        verdict(&input, expected);
    }
    for (body, expected) in [(1, ""), (2, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binder(8, "forallE", 0, 0),
                binder(9, "lam", 1, body),
                binding(10, 7, 0, 9),
                definition(1, 8, 10),
            ],
        );
        verdict(&input, expected);
    }
    for (body, expected) in [(1, ""), (7, "invalid")] {
        let input = append(
            &sorts(),
            &[
                binding(8, 7, 0, body),
                binder(9, "forallE", 0, 1),
                definition(1, 8, 9),
            ],
        );
        verdict(&input, expected);
    }
}

#[test]
fn let_and_constant_scopes() {
    let mut source = definition(1, 11, 8);
    source["def"]["levelParams"] = json!([2]);
    let prefix = append(
        &sorts(),
        &[
            json!({"il":2,"param":2}),
            json!({"il":3,"succ":2}),
            json!({"il":4,"succ":3}),
            json!({"ie":8,"sort":2}),
            json!({"ie":9,"sort":3}),
            json!({"ie":10,"sort":4}),
            binding(11, 10, 9, 1),
            source,
        ],
    );
    for (name, levels, expected) in [
        (1, json!([0]), ""),
        (1, json!([1]), "invalid"),
        (1, json!([]), "invalid"),
        (3, json!([]), "invalid"),
    ] {
        let input = append(
            &prefix,
            &[
                json!({"ie":12,"const":{"name":name,"us":levels}}),
                binding(13, 7, 0, 12),
            ],
        );
        verdict(&append(&input, &[definition(3, 7, 13)]), expected);
        verdict(&append(&input, &[definition(3, 13, 4)]), expected);
    }
}

#[test]
fn product_under_let() {
    let prefix = append(&sorts(), &[binder(8, "forallE", 1, 2), binding(9, 7, 0, 8)]);
    verdict(&append(&prefix, &[definition(1, 7, 9)]), "");
    verdict(&append(&prefix, &[definition(1, 0, 9)]), "invalid");
}

#[test]
fn scoped_product_does_not_skip_let_checks() {
    let prefix = append(
        &sorts(),
        &[
            binder(8, "forallE", 0, 0),
            binder(9, "forallE", 8, 8),
            binder(10, "lam", 8, 1),
        ],
    );
    verdict(&append(&prefix, &[definition(1, 9, 10)]), "");
    for (annotation, expected) in [(7, ""), (0, "invalid")] {
        let input = append(
            &prefix,
            &[binding(11, annotation, 0, 10), definition(1, 9, 11)],
        );
        verdict(&input, expected);
    }
}

#[test]
fn definition_let_scope() {
    let prefix = append(&sorts(), &[binding(8, 7, 0, 7)]);
    verdict(&append(&prefix, &[definition(1, 8, 1)]), "invalid");
    let prefix = append(&sorts(), &[binding(8, 7, 0, 1)]);
    for (body, expected) in [(0, ""), (2, "invalid")] {
        let input = append(
            &prefix,
            &[binder(9, "forallE", 8, body), definition(1, 7, 9)],
        );
        verdict(&input, expected);
    }
}

#[test]
fn anonymous_definition_uses_the_same_checked_environment() {
    let prefix = append(&sorts(), &[json!({"ie":8,"const":{"name":0,"us":[]}})]);
    let source = definition(0, 7, 0);
    let alias = definition(3, 7, 8);
    verdict(&append(&prefix, &[source.clone(), alias.clone()]), "");
    verdict(&append(&prefix, &[alias]), "invalid");
    verdict(&append(&prefix, &[source.clone(), source]), "invalid");
    verdict(&append(&prefix, &[definition(0, 7, 8)]), "invalid");
}

#[test]
fn standalone_definitions() {
    let prefix = sorts();
    let mut decl = definition(1, 7, 0);
    for hints in [json!("opaque"), json!("abbrev"), json!({"regular":1})] {
        decl["def"]["hints"] = hints;
        verdict(&append(&prefix, &[decl.clone()]), "");
    }
    verdict(&append(&prefix, &[decl.clone(), decl]), "invalid");
    verdict(&append(&prefix, &[definition(1, 0, 7)]), "invalid");
    verdict(&append(&prefix, &[definition(1, 4, 6)]), "");
    for (ty, value) in [(7, 7), (0, 0), (6, 6), (1, 0), (7, 1), (4, 5)] {
        verdict(&append(&prefix, &[definition(1, ty, value)]), "invalid");
    }
    verdict(&append(&prefix, &[theorem(1, 7, 0)]), "invalid");
    verdict(
        &append(&prefix, &[app(8, 6, 0), definition(1, 8, 0)]),
        "invalid",
    );
}

#[test]
fn beta_with_product_values() {
    let prefix = append(
        &sorts(),
        &[
            binder(8, "lam", 7, 4),
            app(9, 8, 0),
            binder(10, "lam", 0, 1),
            app(11, 10, 4),
            binder(12, "lam", 9, 1),
            binder(13, "lam", 11, 1),
            app(14, 8, 4),
        ],
    );
    for (ty, value, expected) in [
        (0, 9, ""),
        (7, 9, "invalid"),
        (0, 11, ""),
        (4, 12, "invalid"),
        (7, 12, "invalid"),
        (4, 13, "invalid"),
        (0, 14, "invalid"),
    ] {
        let stream = append(&prefix, &[definition(1, ty, value)]);
        compare(&stream, expected, i32::from(!expected.is_empty()));
    }
    let mut polymorphic = definition(1, 0, 11);
    polymorphic["def"]["levelParams"] = json!([2]);
    let restricted = append(&prefix.replace("3.2.0", "3.1.0"), &[polymorphic]);
    assert!(verdict(&restricted, "unsupported").contains("3.1.0 polymorphic definition value"));
}

#[test]
fn scoped_definition_types() {
    let prefix = append(
        &sorts(),
        &[
            json!({"il":2,"param":2}),
            json!({"il":3,"succ":2}),
            json!({"ie":8,"sort":2}),
            json!({"ie":9,"sort":3}),
            binder(10, "forallE", 8, 3),
            binder(11, "lam", 8, 5),
            binder(12, "forallE", 0, 0),
            binder(13, "forallE", 0, 1),
            binder(14, "forallE", 8, 1),
            binder(15, "forallE", 1, 1),
            binder(16, "forallE", 8, 15),
            binder(17, "lam", 0, 5),
            json!({"il":4,"imax":[3,2]}),
            json!({"ie":18,"sort":4}),
            binder(19, "forallE", 7, 2),
            binder(20, "lam", 0, 19),
            binder(21, "forallE", 7, 1),
            binder(22, "lam", 0, 1),
            app(23, 22, 1),
            binder(24, "lam", 0, 23),
        ],
    );
    for (ty, value, expected) in [
        (9, 8, ""),
        (10, 11, ""),
        (10, 17, "invalid"),
        (7, 12, ""),
        (0, 13, ""),
        (0, 12, "invalid"),
        (8, 14, "invalid"),
        (16, 11, "invalid"),
        (18, 14, ""),
        (18, 10, ""),
        (9, 10, "invalid"),
        (12, 20, ""),
        (7, 21, "invalid"),
        (12, 24, ""),
        (13, 24, "invalid"),
    ] {
        let mut decl = definition(1, ty, value);
        decl["def"]["levelParams"] = json!([2]);
        verdict(&append(&prefix, &[decl]), expected);
    }
    for (ty, value) in [(9, 0), (7, 8), (7, 14)] {
        verdict(&append(&prefix, &[definition(1, ty, value)]), "invalid");
    }
    let mut scoped = definition(1, 9, 8);
    for params in [json!([0]), json!([2, 2])] {
        scoped["def"]["levelParams"] = params;
        verdict(&append(&prefix, &[scoped.clone()]), "malformed");
    }
    scoped["def"]["levelParams"] = json!([2]);
    verdict(&append(&prefix, &[scoped, definition(3, 9, 8)]), "invalid");
}

#[test]
fn definition_authority() {
    let base = definition(1, 4, 6);
    for key in [
        "safety",
        "hints",
        "all",
        "levelParams",
        "value",
        "type",
        "name",
    ] {
        let mut decl = base.clone();
        decl["def"].as_object_mut().unwrap().remove(key);
        verdict(&append(primitives(), &[decl]), "malformed");
    }
    for (key, field, expected) in [
        ("safety", json!("unsafe"), "unsupported"),
        ("safety", json!("partial"), "unsupported"),
        ("safety", json!("trusted"), "malformed"),
        ("isRecursive", json!(true), "malformed"),
        ("all", json!([1, 2]), "unsupported"),
        ("all", json!([2]), "malformed"),
        ("all", json!([]), "malformed"),
        ("all", json!([1, 1]), "malformed"),
        ("hints", json!("other"), "malformed"),
        ("hints", json!({"opaque":null}), "malformed"),
        ("hints", json!({"regular":-1}), "malformed"),
        ("hints", json!([1]), "malformed"),
        ("hints", json!({"regular":0,"other":1}), "malformed"),
    ] {
        let mut decl = base.clone();
        decl["def"][key] = field;
        verdict(&append(primitives(), &[decl]), expected);
    }
    let mut missing = definition(0, 4, 6);
    missing["def"]["all"] = json!([1]);
    verdict(&append(primitives(), &[missing]), "malformed");
    verdict(
        &append(primitives(), &[json!({"opaque":base["def"]})]),
        "unsupported",
    );
    let valid = append(primitives(), &[base]);
    verdict(
        &valid.replace("\"safe\"", "\"unsafe\",\"safety\":\"safe\""),
        "malformed",
    );
    verdict(
        &valid.replace(r#""opaque""#, r#"{"regular":1,"regular":2}"#),
        "malformed",
    );
    verdict(
        &valid.replace(r#""opaque""#, r#"{"regular":4294967296}"#),
        "malformed",
    );
    verdict(
        &append(
            primitives(),
            &[
                json!({"ie":7,"const":{"name":1,"us":[]}}),
                definition(1, 4, 7),
            ],
        ),
        "invalid",
    );
}

#[test]
fn checked_definition_references() {
    let mut source = definition(1, 9, 10);
    source["def"]["levelParams"] = json!([2]);
    let prefix = append(
        &sorts(),
        &[
            json!({"il":2,"param":2}),
            json!({"ie":8,"sort":2}),
            binder(9, "forallE", 8, 3),
            binder(10, "lam", 8, 5),
            source,
        ],
    );
    for (levels, expected) in [
        (json!([0]), ""),
        (json!([1]), "invalid"),
        (json!([2]), "invalid"),
        (json!([]), "invalid"),
        (json!([0, 0]), "invalid"),
    ] {
        let reference = json!({"ie":11,"const":{"name":1,"us":levels}});
        for alias in [theorem(3, 4, 11), definition(3, 4, 11)] {
            verdict(&append(&prefix, &[reference.clone(), alias]), expected);
        }
    }
    let reference = json!({"ie":8,"const":{"name":1,"us":[]}});
    let prefix = append(&sorts(), &[reference]);
    let source = definition(1, 7, 0);
    let alias = definition(3, 7, 8);
    verdict(
        &append(&prefix, &[alias.clone(), source.clone()]),
        "invalid",
    );
    verdict(&append(&prefix, &[source.clone(), alias]), "");
    verdict(&append(&prefix, &[source, definition(3, 0, 8)]), "invalid");

    let proof = json!({"ie":7,"const":{"name":1,"us":[]}});
    let prefix = append(primitives(), &[proof]);
    let alias = definition(3, 4, 7);
    verdict(&append(&prefix, &[theorem(1, 4, 6), alias.clone()]), "");
    verdict(
        &append(&prefix, &[theorem(1, 4, 5), alias.clone()]),
        "invalid",
    );
    let mut unsafe_source = definition(1, 4, 6);
    unsafe_source["def"]["safety"] = json!("unsafe");
    verdict(&append(&prefix, &[unsafe_source, alias]), "unsupported");
}

#[test]
fn validate_constants_before_unfolding_type_aliases() {
    let mut source = definition(1, 7, 0);
    source["def"]["levelParams"] = json!([2]);
    let prefix = append(&sorts(), &[json!({"il":2,"param":2}), source]);
    for (name, levels, expected) in [
        (1, json!([0]), ""),
        (1, json!([]), "invalid"),
        (1, json!([2]), "invalid"),
        (3, json!([0]), "invalid"),
    ] {
        let input = append(
            &prefix,
            &[
                json!({"ie":8,"const":{"name":name,"us":levels}}),
                binder(9, "forallE", 8, 3),
            ],
        );
        for decl in [definition(3, 8, 4), theorem(3, 9, 6)] {
            verdict(&append(&input, &[decl]), expected);
        }
    }
    let proof = json!({"ie":7,"const":{"name":1,"us":[]}});
    verdict(&append(IDENTITY, &[proof, theorem(3, 7, 6)]), "invalid");
}

#[test]
fn checked_declaration_eof() {
    let valid = append(primitives(), &[definition(1, 4, 6)]);
    verdict("", "malformed");
    verdict(IDENTITY.lines().next().unwrap(), "malformed");
    verdict(primitives(), "malformed");
    verdict(valid.trim_end(), "");
    verdict(&format!("{valid}{{\"def\":"), "malformed");
    verdict(&append(&valid, &[json!({"ie":7,"sort":42})]), "malformed");
    let mut partial = definition(2, 4, 6);
    partial["def"]["safety"] = json!("partial");
    verdict(&append(&valid, &[partial]), "unsupported");
    verdict(
        &append(&valid, &[definition(2, 4, 6), theorem(3, 4, 6)]),
        "",
    );
    let mixed = append(IDENTITY, &[definition(2, 4, 6)]);
    verdict(&mixed, "");
    verdict(&append(&mixed, &[theorem(3, 4, 6)]), "");
    let wrong_tail = append(&mixed, &[binder(7, "lam", 1, 2), binder(8, "lam", 0, 7)]);
    verdict(&append(&wrong_tail, &[theorem(3, 4, 8)]), "invalid");
    verdict(&append(&wrong_tail, &[definition(3, 4, 8)]), "invalid");
    for decl in [
        theorem(1, 4, 6),
        definition(1, 4, 6),
        theorem(2, 4, 1),
        definition(2, 4, 1),
    ] {
        verdict(&append(&valid, &[decl]), "invalid");
    }
    verdict(&append(IDENTITY, &[definition(1, 4, 6)]), "invalid");
    verdict(
        &append(
            &valid,
            &[
                json!({"in":4,"str":{"pre":0,"str":"propId"}}),
                definition(4, 4, 6),
            ],
        ),
        "invalid",
    );
}
