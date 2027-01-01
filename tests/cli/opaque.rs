use super::definitions::definition;
use super::*;

fn opaque(name: u32, ty: u32, value: u32) -> Value {
    json!({"opaque":{"all":[name],"isUnsafe":false,"levelParams":[],"name":name,
                     "type":ty,"value":value}})
}

fn sorts() -> String {
    append(
        primitives(),
        &[json!({"il":1,"succ":0}), json!({"ie":7,"sort":1})],
    )
}

#[test]
fn checked_body() {
    let valid = append(&sorts(), &[opaque(1, 7, 0)]);
    verdict(&valid, "");
    verdict(
        &valid
            .replace("propId", "anotherName")
            .replace("lean4export", "other")
            .replace("4b0b4e96", "00000000"),
        "",
    );
}

#[test]
fn body_type_mismatch() {
    for (ty, value) in [(6, 6), (1, 0), (7, 7), (4, 5)] {
        verdict(&append(&sorts(), &[opaque(1, ty, value)]), "invalid");
    }
}

#[test]
fn unused_argument() {
    let prefix = append(
        primitives(),
        &[
            binder(7, "forallE", 0, 0),
            binder(8, "forallE", 0, 7),
            binder(9, "lam", 0, 2),
            binder(10, "lam", 0, 9),
            opaque(1, 8, 10),
            json!({"ie":11,"const":{"name":1,"us":[]}}),
            app(12, 11, 1),
        ],
    );
    for (argument, expected) in [(1, ""), (0, "invalid")] {
        let stream = append(
            &prefix,
            &[
                app(13, 12, argument),
                binder(14, "lam", 0, 13),
                opaque(2, 7, 14),
            ],
        );
        verdict(&stream, expected);
    }
}

#[test]
fn enumeration_checks_the_unselected_minor() {
    let (application, _) = include_str!("../fixtures/enumeration-application.ndjson")
        .split_once(r#"{"def""#)
        .unwrap();
    let prefix = include_str!("../fixtures/enumeration.ndjson");
    let valid = append(&format!("{prefix}{application}"), &[opaque(6, 39, 36)]);
    verdict(&valid, "");
    let forged = valid.replace(r#""fn":28,"arg":24"#, r#""fn":28,"arg":5"#);
    assert_eq!(
        verdict(&forged, "invalid"),
        "invalid: product type mismatch\n"
    );
}

#[test]
fn indexed_computation_checks_the_witness() {
    let (prefix, _) = include_str!("../fixtures/indexed.ndjson")
        .split_once(r#"{"def""#)
        .unwrap();
    let mut declaration = opaque(15, 52, 63);
    declaration["opaque"]["levelParams"] = json!([2, 16]);
    let valid = append(prefix, &[declaration]);
    verdict(&valid, "");
    let forged = valid.replace(r#""arg":47,"fn":58"#, r#""arg":13,"fn":58"#);
    assert_eq!(
        verdict(&forged, "invalid"),
        "invalid: product type mismatch\n"
    );
}

#[test]
fn prior_checked_signature() {
    let mut prior = definition(1, 8, 10);
    prior["def"]["levelParams"] = json!([2]);
    let mut hidden = opaque(2, 4, 11);
    hidden["opaque"]["levelParams"] = json!([3]);
    let stream = append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            json!({"ie":7,"sort":1}),
            binder(8, "forallE", 7, 3),
            binder(9, "lam", 1, 1),
            binder(10, "lam", 7, 9),
            prior,
            json!({"ie":11,"const":{"name":1,"us":[0]}}),
            hidden,
            json!({"ie":12,"const":{"name":2,"us":[0]}}),
            theorem(3, 4, 12),
        ],
    );
    verdict(&stream, "");
    for name in [1, 2] {
        let before = format!(r#""name":{name},"us":[0]"#);
        verdict(
            &stream.replace(&before, &before.replace("[0]", "[]")),
            "invalid",
        );
    }
}

#[test]
fn anonymous_opaque_uses_prior_declarations() {
    let prefix = append(primitives(), &[json!({"ie":7,"const":{"name":0,"us":[]}})]);
    verdict(&append(&prefix, &[opaque(0, 4, 6), opaque(3, 4, 7)]), "");
    verdict(&append(&prefix, &[opaque(0, 4, 7)]), "invalid");
    verdict(
        &append(&prefix, &[opaque(0, 4, 6), opaque(0, 4, 6)]),
        "invalid",
    );
}

#[test]
fn self_reference() {
    let prefix = append(&sorts(), &[json!({"ie":8,"const":{"name":1,"us":[]}})]);
    for decl in [opaque(1, 7, 8), opaque(1, 8, 0)] {
        verdict(&append(&prefix, &[decl]), "invalid");
    }
}

#[test]
fn forward_reference() {
    let prefix = append(&sorts(), &[json!({"ie":8,"const":{"name":2,"us":[]}})]);
    verdict(
        &append(&prefix, &[opaque(1, 7, 8), opaque(2, 7, 0)]),
        "invalid",
    );
    verdict(&append(&prefix, &[opaque(2, 7, 0), opaque(1, 7, 8)]), "");
}

#[test]
fn rigid_conversion() {
    let prefix = append(
        &sorts(),
        &[
            opaque(1, 7, 0),
            opaque(2, 7, 0),
            json!({"ie":8,"const":{"name":1,"us":[]}}),
            json!({"ie":9,"const":{"name":2,"us":[]}}),
            binder(10, "lam", 8, 1),
            json!({"in":4,"str":{"pre":0,"str":"propId"}}),
            json!({"ie":11,"const":{"name":4,"us":[]}}),
        ],
    );
    for (result, expected) in [(8, ""), (11, ""), (0, "invalid"), (9, "invalid")] {
        verdict(
            &append(
                &prefix,
                &[binder(12, "forallE", 8, result), definition(3, 12, 10)],
            ),
            expected,
        );
    }
}

#[test]
fn record_authority() {
    let base = opaque(1, 4, 6);
    for key in base["opaque"].as_object().unwrap().keys() {
        let mut decl = base.clone();
        decl["opaque"].as_object_mut().unwrap().remove(key);
        verdict(&append(primitives(), &[decl]), "malformed");
    }
    for (key, value) in [
        ("safety", json!("safe")),
        ("isUnsafe", json!(0)),
        ("all", json!([])),
        ("all", json!([2])),
        ("all", json!([1, 1])),
    ] {
        let mut decl = base.clone();
        decl["opaque"][key] = value;
        verdict(&append(primitives(), &[decl]), "malformed");
    }
    let valid = append(primitives(), &[base]);
    verdict(
        &valid.replace("false", r#"true,"isUnsafe":false"#),
        "malformed",
    );
}

#[test]
fn unsupported_prerequisites() {
    let valid = append(primitives(), &[opaque(1, 4, 6)]);
    verdict(&valid.replace("false", "true"), "unsupported");
    verdict(
        &valid.replace(r#""all":[1]"#, r#""all":[1,2]"#),
        "unsupported",
    );
    verdict(&append(&valid, &[json!({"ie":7,"natVal":0})]), "malformed");
    let missing_nat = append(&valid, &[json!({"ie":7,"natVal":"0"})]);
    assert_eq!(
        verdict(&missing_nat, "unsupported"),
        "unsupported: unchecked natural type\n"
    );
}

#[test]
fn scoped_type_conversion() {
    verdict(
        &append(primitives(), &[app(7, 6, 0), opaque(2, 7, 0)]),
        "invalid",
    );
    let mut polymorphic = opaque(1, 7, 0);
    polymorphic["opaque"]["levelParams"] = json!([3]);
    for (decl, levels, other, expected) in [
        (polymorphic, json!([0]), json!([1]), "invalid"),
        (definition(1, 7, 0), json!([]), json!([]), ""),
    ] {
        let input = append(
            &sorts(),
            &[
                decl,
                json!({"ie":8,"const":{"name":1,"us":levels}}),
                json!({"ie":9,"const":{"name":1,"us":other}}),
                binder(10, "lam", 8, 1),
            ],
        );
        for (result, verdict_kind) in [(8, ""), (9, expected), (0, expected)] {
            verdict(
                &append(
                    &input,
                    &[binder(11, "forallE", 8, result), opaque(2, 11, 10)],
                ),
                verdict_kind,
            );
        }
    }
}

#[test]
fn publication_and_eof() {
    let valid = append(primitives(), &[opaque(1, 4, 6)]);
    let alias = json!({"in":4,"str":{"pre":0,"str":"propId"}});
    verdict(&append(&valid, &[alias, definition(4, 4, 6)]), "invalid");
    verdict(&append(IDENTITY, &[opaque(1, 4, 6)]), "invalid");
    verdict(&append(&valid, &[opaque(2, 4, 5)]), "invalid");
    verdict(&format!("{valid}{{"), "malformed");
}
