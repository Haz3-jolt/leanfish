use super::{IDENTITY, app, append, binder, json, verdict};

const OLD: &str = include_str!("../fixtures/identity31.ndjson");

#[test]
fn paired_identity_and_wrong_binder() {
    for stream in [OLD, IDENTITY] {
        verdict(stream, "");
        let wrong = stream.replace(r#""body":1,"name":3"#, r#""body":2,"name":3"#);
        assert_eq!(verdict(&wrong, "invalid"), "invalid: proof type mismatch\n");
    }
}

#[test]
fn dependent_definition_then_constant_boundary() {
    let input = append(
        OLD,
        &[
            json!({"in":4,"num":{"pre":1,"i":0}}),
            app(7, 6, 2),
            app(8, 7, 1),
            binder(9, "lam", 1, 8),
            binder(10, "lam", 0, 9),
            json!({"def":{"name":4,"levelParams":[],"type":4,"value":10,"all":[4],
            "safety":"safe","hints":{"regular":1}}}),
        ],
    );
    verdict(&input, "");
    verdict(&input.replace(r#""arg":1"#, r#""arg":2"#), "invalid");
    verdict(&input.replace(r#""safe""#, r#""unsafe""#), "unsupported");
    verdict(
        &append(&input, &[json!({"ie":11,"const":{"name":4,"us":[]}})]),
        "unsupported",
    );
    verdict(
        &append(&input, &[json!({"ie":11,"const":{"name":4,"us":[1]}})]),
        "malformed",
    );
}

#[test]
fn exact_profile_and_strict_records() {
    for version in ["3.1", "3.1.00", "3.1.1", "3.2.1", "3.1.0 ", "4.0.0"] {
        let stream = OLD.replace(
            r#""format":{"version":"3.1.0""#,
            &format!(r#""format":{{"version":"{version}""#),
        );
        verdict(&stream, "unsupported");
    }
    verdict(&OLD.replacen("3.1.0", "other", 1), "");
    verdict(&format!("{OLD}{IDENTITY}"), "malformed");
    for (field, bad) in [
        (r#""ie":1"#, r#""ie":1,"i\u0065":1"#),
        (r#""body":5"#, r#""body":5,"body":1"#),
        (r#""body":5"#, r#""body":6"#),
        (r#""ie":0"#, r#""il":0"#),
        (r#""all":[1]"#, r#""all":[1],"extra":false"#),
        (r#""sort":0"#, r#""sort":1"#),
    ] {
        verdict(&OLD.replace(field, bad), "malformed");
    }
}

#[test]
fn outside_profile_never_counts_as_checked() {
    for record in [
        r#"{"inductive":{"types":[{"name":1,"type":0,"levelParams":[],"numParams":0,"numIndices":0,"all":[1],"ctors":[],"numNested":0,"isRec":false,"isReflexive":false,"isUnsafe":false}],"ctors":[],"recs":[]}}"#,
        r#"{"ie":7,"byteArrayVal":"12"}"#,
        r#"{"il":1,"imax":[0,0]}"#,
        r#"{"futureExpr":{},"ie":7}"#,
        r#"{"ie":7,"letE":{"name":1,"type":0,"value":0,"body":1,"nondep":false}}"#,
        r#"{"axiom":{"name":2,"type":0,"levelParams":[],"isUnsafe":false}}"#,
    ] {
        verdict(&format!("{OLD}{record}"), "unsupported");
    }
}

#[test]
fn scoped_product_retry_depends_on_profile_and_parameters() {
    for (stream, polymorphic) in [(OLD, "unsupported"), (IDENTITY, "")] {
        let prefix = stream.split_once(r#"{"thm""#).unwrap().0;
        let product = append(
            prefix,
            &[binder(7, "forallE", 4, 4), binder(8, "lam", 4, 1)],
        );
        let arrow = append(
            prefix,
            &[
                json!({"ie":7,"bvar":2}),
                binder(8, "forallE", 2, 7),
                binder(9, "forallE", 3, 8),
                binder(10, "forallE", 0, 9),
                binder(11, "lam", 3, 1),
                binder(12, "lam", 0, 11),
                binder(13, "lam", 3, 2),
                binder(14, "lam", 0, 13),
            ],
        );
        for (input, ty, value, category) in [
            (&product, 7, 8, ""),
            (&arrow, 10, 12, ""),
            (&arrow, 10, 14, "invalid"),
        ] {
            for params in [vec![], vec![2]] {
                let expected = if params.is_empty() || polymorphic.is_empty() {
                    category
                } else {
                    polymorphic
                };
                let mut declaration = super::theorem(1, ty, value);
                declaration["thm"]["levelParams"] = json!(params);
                verdict(&append(input, &[declaration]), expected);
                let mut definition = super::definitions::definition(1, ty, value);
                definition["def"]["levelParams"] = json!(params);
                verdict(&append(input, &[definition]), expected);
            }
        }
    }
}

#[test]
fn implicit_imax_is_not_portable() {
    for (stream, expected) in [(OLD, "unsupported"), (IDENTITY, "")] {
        let prefix = stream.split_once(r#"{"ie":0"#).unwrap().0;
        let input = append(
            prefix,
            &[
                json!({"in":3,"str":{"pre":0,"str":"v"}}),
                json!({"il":1,"param":2}),
                json!({"il":2,"param":3}),
                json!({"il":3,"max":[1,2]}),
                json!({"ie":0,"sort":1}),
                json!({"ie":1,"sort":3}),
                binder(2, "forallE", 1, 1),
                binder(3, "forallE", 0, 2),
                json!({"ie":4,"bvar":1}),
                binder(5, "forallE", 4, 4),
                binder(6, "lam", 1, 5),
                binder(7, "lam", 0, 6),
                json!({"def":{"name":1,"levelParams":[2,3],"type":3,"value":7,"all":[1],
                "safety":"safe","hints":{"regular":1}}}),
            ],
        );
        verdict(&input, expected);
    }
}
