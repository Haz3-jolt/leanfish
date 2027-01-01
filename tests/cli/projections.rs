use super::{
    IDENTITY, app, append, binder, definitions::definition, json, lets::binding, theorem, verdict,
};

#[test]
fn projection_receiver_head() {
    let (groups, _) = include_str!("../fixtures/structures.ndjson")
        .split_once(r#"{"in":20,"#)
        .unwrap();
    let mut alias = definition(5, 58, 59);
    alias["def"]["hints"] = json!("abbrev");
    let prefix = append(
        groups,
        &[
            json!({"ie":56,"const":{"name":1,"us":[0]}}),
            json!({"ie":57,"sort":0}),
            json!({"il":4,"succ":0}),
            json!({"ie":58,"sort":4}),
            app(59, 56, 57),
            alias,
            json!({"ie":60,"const":{"name":5,"us":[]}}),
            json!({"ie":61,"const":{"name":11,"us":[0]}}),
            app(62, 61, 57),
            binder(63, "forallE", 58, 58),
            definition(13, 63, 56),
            json!({"ie":64,"const":{"name":13,"us":[]}}),
            app(65, 64, 57),
        ],
    );
    for (domain, expected) in [(59, ""), (60, ""), (62, "invalid"), (65, "")] {
        let input = append(
            &prefix,
            &[
                json!({"ie":66,"proj":{"typeName":1,"idx":0,"struct":2}}),
                binder(67, "forallE", domain, 57),
                binder(68, "lam", domain, 66),
                definition(8, 67, 68),
            ],
        );
        let diagnostic = verdict(&input, expected);
        if expected == "invalid" {
            assert_eq!(diagnostic, "invalid: projection receiver type mismatch\n");
        }
    }
}

#[test]
fn projection_before_constructor_inference_preserves_universe_checks() {
    let (parcel, _) = include_str!("../fixtures/structures.ndjson")
        .split_once(r#"{"in":11,"#)
        .unwrap();
    for (level, expected) in [(0, ""), (4, "invalid")] {
        let input = append(
            parcel,
            &[
                json!({"il":4,"succ":0}),
                json!({"ie":28,"sort":0}),
                json!({"ie":29,"const":{"name":1,"us":[0]}}),
                app(30, 29, 28),
                json!({"ie":31,"proj":{"typeName":1,"idx":0,"struct":2}}),
                json!({"ie":32,"const":{"name":4,"us":[0]}}),
                app(33, 32, 28),
                app(34, 33, 2),
                json!({"ie":35,"const":{"name":4,"us":[level]}}),
                app(36, 35, 28),
                app(37, 36, 4),
                binding(38, 30, 34, 37),
                binding(39, 28, 31, 38),
                binder(40, "lam", 30, 39),
                binder(41, "forallE", 30, 30),
                definition(8, 41, 40),
            ],
        );
        verdict(&input, expected);
    }
}

#[test]
fn dependent_projection_under_binders() {
    let prefix = append(
        include_str!("../fixtures/nbox.ndjson"),
        &[
            binder(28, "forallE", 2, 4),
            binder(29, "forallE", 0, 28),
            binder(30, "lam", 2, 2),
            binder(31, "lam", 0, 30),
            definition(4, 29, 31),
            json!({"ie":32,"const":{"name":4,"us":[]}}),
            json!({"ie":33,"sort":0}),
            app(34, 3, 33),
        ],
    );
    for (owner, index, source, expected) in [
        (1, 0, 2, ""),
        (1, 1, 2, "invalid"),
        (1, 0, 4, "invalid"),
        (3, 0, 2, "invalid"),
        (2, 0, 2, "unsupported"),
    ] {
        let terms = append(
            &prefix,
            &[
                json!({"ie":35,"proj":{"typeName":owner,"idx":index,"struct":source}}),
                app(36, 32, 33),
                app(37, 36, 35),
                binding(38, 33, 37, 28),
                binder(39, "forallE", 34, 38),
                binding(40, 33, 37, 30),
                binder(41, "lam", 34, 40),
            ],
        );
        for declaration in [theorem(8, 39, 41), definition(8, 39, 41)] {
            verdict(&append(&terms, &[declaration]), expected);
        }
    }
}

#[test]
fn projection_rejects_verified_enumerations() {
    let input = append(
        include_str!("../fixtures/enumeration.ndjson"),
        &[
            json!({"ie":22,"proj":{"typeName":1,"idx":0,"struct":2}}),
            definition(5, 1, 22),
        ],
    );
    assert_eq!(verdict(&input, "invalid"), "invalid: not a structure\n");
}

#[test]
fn projection_checks_the_constructor_argument() {
    let prefix = include_str!("../fixtures/nbox.ndjson");
    for (value, expected) in [(2, ""), (28, "invalid"), (4, "invalid")] {
        let input = append(
            prefix,
            &[
                json!({"ie":28,"sort":0}),
                app(29, 11, 28),
                app(30, 29, value),
                json!({"ie":31,"proj":{"typeName":1,"idx":0,"struct":30}}),
                binder(32, "lam", 28, 31),
                binder(33, "forallE", 28, 28),
                definition(8, 33, 32),
            ],
        );
        verdict(&input, expected);
        if expected.is_empty() {
            let disabled = input.replace("\"hasProjections\":true", "\"hasProjections\":false");
            verdict(&disabled, "invalid");
            verdict(
                &disabled.replace("\"hasEta\":true", "\"hasEta\":false"),
                "invalid",
            );
            verdict(
                &input.replace("\"numFields\":1", "\"numFields\":2"),
                "malformed",
            );
        }
    }
}

#[test]
fn projection_payload_is_exact() {
    for payload in [
        r#"{"typeName":1,"struct":6}"#,
        r#"{"typeName":1,"struct":6,"idx":-1}"#,
        r#"{"typeName":1,"struct":6,"idx":"0"}"#,
        r#"{"typeName":1,"struct":6,"idx":0,"idx":1}"#,
        r#"{"typeName":1,"struct":6,"idx":0,"hasProjections":true}"#,
    ] {
        verdict(
            &format!("{IDENTITY}{{\"ie\":7,\"proj\":{payload}}}"),
            "malformed",
        );
    }
}

#[test]
fn projection_requires_verified_declarations() {
    let export = include_str!("../fixtures/prod-snd.ndjson");
    let prefix: String = export
        .split_inclusive('\n')
        .take_while(|line| !line.contains("\"proj\":"))
        .collect();
    verdict(&prefix, "");
    verdict(export, "");
    for index in [0, 2, u32::MAX] {
        verdict(
            &export.replace(r#""idx":1"#, &format!(r#""idx":{index}"#)),
            "invalid",
        );
    }
    let disabled = export
        .replace(r#""hasEta":true"#, r#""hasEta":false"#)
        .replace(r#""hasProjections":true"#, r#""hasProjections":false"#);
    verdict(&disabled, "invalid");
    for index in [0, 1, u32::MAX] {
        let input =
            format!(r#"{IDENTITY}{{"ie":7,"proj":{{"typeName":1,"idx":{index},"struct":6}}}}"#);
        assert_eq!(
            verdict(&input, "unsupported"),
            "unsupported: unchecked projection\n"
        );
    }
}

#[test]
fn unused_projection_is_not_checked_by_structure_publication() {
    let prefix = include_str!("../fixtures/nbox.ndjson");
    verdict(prefix, "");
    let input = format!(r#"{prefix}{{"ie":28,"proj":{{"typeName":1,"idx":0,"struct":2}}}}"#);
    assert_eq!(
        verdict(&input, "unsupported"),
        "unsupported: unchecked projection\n"
    );
}
