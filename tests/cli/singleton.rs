use super::{Command, Stdio, Write, verdict};

const EXPORT: &str = include_str!("../fixtures/singletons.ndjson");

fn isolated(family: u32) -> String {
    let mut stream = String::new();
    for line in EXPORT.lines() {
        let record: serde_json::Value = serde_json::from_str(line).unwrap();
        let group = record.get("inductive");
        if group.is_some_and(|group| group["types"][0]["name"] != family) {
            continue;
        }
        stream.push_str(line);
        stream.push('\n');
        if group.is_some() {
            return stream;
        }
    }
    panic!("missing family {family}");
}

fn cases(mut check: impl FnMut(&str, &str)) {
    check(EXPORT, "");
    check(
        &EXPORT.replace("Token", "Stamp").replace("mint", "issue"),
        "",
    );
    check(&EXPORT.replace("Witness", "Evidence"), "");
    let token = isolated(1);
    let record = token.lines().last().unwrap();
    let prefix = &token[..token.len() - record.len() - 1];
    for (path, expected) in [
        ("/inductive/types/0/type", "unsupported"),
        ("/inductive/ctors/0/type", "invalid"),
        ("/inductive/recs/0/rules/0/rhs", "invalid"),
    ] {
        let mut group: serde_json::Value = serde_json::from_str(record).unwrap();
        let term = group.pointer_mut(path).unwrap();
        let body = serde_json::from_value(term.take()).unwrap();
        *term = serde_json::json!(15);
        let wrapped = super::append(
            prefix,
            &[
                serde_json::json!({"il":3,"succ":1}),
                serde_json::json!({"ie":14,"sort":3}),
                super::lets::binding(15, 14, 0, body),
                group,
            ],
        );
        check(&wrapped, expected);
    }
    let computed_sort = token
        .replace(
            r#"{"inductive":"#,
            r#"{"il":3,"succ":1}
{"ie":14,"sort":3}
{"ie":15,"letE":{"name":7,"type":14,"value":0,"body":4,"nondep":false}}
{"inductive":"#,
        )
        .replace(r#""numParams":0,"type":0}"#, r#""numParams":0,"type":15}"#);
    check(&computed_sort, "unsupported");
    let alias = super::append(
        &token,
        &[
            serde_json::json!({"in":9,"str":{"pre":0,"str":"Alias"}}),
            serde_json::json!({"def":{"name":9,"all":[9],"levelParams":[2],"type":0,"value":1,"safety":"safe","hints":"abbrev"}}),
        ],
    );
    check(&alias, "");
    let tally = include_str!("../fixtures/recursive.ndjson")
        .split_once("{\"in\":12,")
        .unwrap()
        .0;
    check(tally, "");
    check(&tally.replace(r#""u""#, r#""lift""#), "invalid");
    let punit = token
        .replace("Token", "PUnit")
        .replace("mint", "unit")
        .replace(r#""u""#, r#""u_1""#)
        .replace(r#""v""#, r#""u""#);
    let multiple = isolated(17)
        .replace(r#""u""#, r#""u_2""#)
        .replace(r#""v""#, r#""u""#)
        .replace(r#""w""#, r#""u_1""#);
    for (input, target) in [
        (token, "u"),
        (isolated(9), "u"),
        (punit, "u_1"),
        (multiple, "u_2"),
    ] {
        check(&input, "");
        let forged = input.replace(&format!("\"{target}\""), r#""lift""#);
        assert_ne!(forged, input);
        check(&forged, "invalid");
    }
    let no_k = EXPORT
        .replace(r#""isK":true"#, r#""isK":false"#)
        .replace(r#""k":true"#, r#""k":false"#);
    check(&no_k, "");
    let small = EXPORT
        .replace(
            r#""body":2,"name":7,"type":15"#,
            r#""body":14,"name":7,"type":15"#,
        )
        .replace(
            r#""hasLargeElim":true,"hasProjections":true,"isImpredicative":false,"isK":true"#,
            r#""hasLargeElim":false,"hasProjections":true,"isImpredicative":false,"isK":true"#,
        )
        .replace(
            r#""k":true,"levelParams":[5]"#,
            r#""k":true,"levelParams":[]"#,
        )
        .replace(
            r#""rules":[{"ctor":10,"nfields":0,"rhs":23}]"#,
            r#""rules":[]"#,
        );
    check(&small, "");
    let impredicative = small.replace(
        r#""hasEta":true,"hasLargeElim":false,"hasProjections":true,"isImpredicative":false"#,
        r#""hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":true"#,
    );
    assert_ne!(impredicative, small);
    check(&impredicative, "");
    check(&small.replace(r#""k":true"#, r#""k":false"#), "invalid");
    check(
        &small.replace(r#""body":14,"name":7"#, r#""body":2,"name":7"#),
        "invalid",
    );
    check(
        &small.replace(
            r#""rules":[]"#,
            r#""rules":[{"ctor":10,"nfields":0,"rhs":23}]"#,
        ),
        "invalid",
    );
    for (from, to) in [
        (r#""numParams":0,"type":1}"#, r#""numParams":0,"type":0}"#),
        (r#""numParams":0,"type":0}"#, r#""numParams":0,"type":4}"#),
        (r#""numParams":0,"type":14}"#, r#""numParams":0,"type":0}"#),
        (r#""us":[1]"#, r#""us":[0]"#),
        (r#""name":3,"us":[1]"#, r#""name":3,"us":[2]"#),
        (r#""us":[1,4]"#, r#""us":[4,1]"#),
        (r#""name":19,"us":[1,4]"#, r#""name":19,"us":[4,1]"#),
        (r#""levelParams":[5,2]"#, r#""levelParams":[2]"#),
        (r#""body":2,"name":7"#, r#""body":0,"name":7"#),
        (r#""arg":5,"fn":4"#, r#""arg":5,"fn":1"#),
        (
            r#""body":8,"name":7,"type":1"#,
            r#""body":8,"name":7,"type":5"#,
        ),
        (r#""bvar":2"#, r#""bvar":1"#),
        (
            r#""body":12,"name":6,"type":3"#,
            r#""body":12,"name":6,"type":0"#,
        ),
        (
            r#""body":4,"name":8,"type":6"#,
            r#""body":4,"name":8,"type":5"#,
        ),
        (r#""body":4,"name":12"#, r#""body":17,"name":12"#),
        (r#""rhs":13"#, r#""rhs":12"#),
        (r#""isK":false"#, r#""isK":true"#),
        (r#""k":true"#, r#""k":false"#),
        (r#""hasEta":true"#, r#""hasEta":false"#),
        (r#""hasProjections":true"#, r#""hasProjections":false"#),
        (r#""hasLargeElim":true"#, r#""hasLargeElim":false"#),
        (r#""isImpredicative":false"#, r#""isImpredicative":true"#),
    ] {
        let forged = EXPORT.replacen(from, to, 1);
        assert_ne!(forged, EXPORT, "{from}");
        check(&forged, "invalid");
    }
    let forged_k = EXPORT
        .replacen(r#""isK":false"#, r#""isK":true"#, 1)
        .replacen(r#""k":false"#, r#""k":true"#, 1);
    check(&forged_k, "invalid");
    let joined = isolated(17)
        .replace(r#""max":[1,4]"#, r#""imax":[1,0]"#)
        .replace(r#""isK":false"#, r#""isK":true"#)
        .replace(r#""k":false"#, r#""k":true"#);
    check(&joined, "");
    check(
        &joined.replace(r#""imax":[1,0]"#, r#""imax":[1,4]"#),
        "invalid",
    );
}

#[test]
fn singleton_declarations() {
    cases(|input, expected| {
        verdict(input, expected);
    });
    for flag in ["isRec", "isUnsafe"] {
        verdict(
            &EXPORT.replacen(&format!("\"{flag}\":false"), &format!("\"{flag}\":true"), 1),
            "unsupported",
        );
    }
    verdict(
        &EXPORT.replacen(r#""nfields":0"#, r#""nfields":1"#, 1),
        "malformed",
    );
    verdict(&format!("{EXPORT}{{}}\n"), "malformed");
}

#[test]
fn computed_singleton_heads_require_reduction() {
    use serde_json::{Value, json};

    let token = isolated(1);
    let (prefix, group) = token.trim_end().rsplit_once('\n').unwrap();
    for head in [
        json!({"ie":14,"letE":{"name":7,"type":0,"value":1,"body":0,"nondep":true}}),
        json!({"ie":14,"proj":{"typeName":1,"idx":0,"struct":5}}),
    ] {
        for member in ["types", "recs"] {
            let mut record: Value = serde_json::from_str(group).unwrap();
            record["inductive"][member][0]["type"] = json!(14);
            let computed = format!("{prefix}\n{head}\n{record}\n");
            assert!(verdict(&computed, "unsupported").contains("reduction"));
        }
    }
}

#[test]
#[ignore = "requires pinned Lean via scripts/check-structures.sh"]
fn singleton_reference() {
    cases(|input, expected| {
        let mut child = Command::new("leanchecker")
            .args(["--from-export", "/dev/stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        let reject = expected == "invalid";
        assert_eq!(output.status.code(), Some(i32::from(reject)), "{output:?}");
        let message = if reject { "rejects" } else { "accepts" };
        let diagnostic = [output.stdout, output.stderr].concat();
        assert!(
            String::from_utf8_lossy(&diagnostic)
                .contains(&format!("Lean default kernel {message}"))
        );
    });
}

#[test]
fn singleton_recursor_computes_a_sort() {
    use super::{app, append, binder, definitions::definition, json};
    // A : Token.rec (fun _ => Type) Prop Token.mint := Token.{0}
    // The recursor reduces to Prop, so A can be a binder domain.
    let prefix = append(
        &isolated(1),
        &[
            json!({"in":9,"str":{"pre":0,"str":"A"}}),
            json!({"in":10,"str":{"pre":0,"str":"identity"}}),
            json!({"il":3,"succ":0}),
            json!({"il":4,"succ":3}),
            json!({"ie":14,"const":{"name":1,"us":[3]}}),
            json!({"ie":15,"sort":3}),
            binder(16, "lam", 14, 15),
            json!({"ie":17,"sort":0}),
            json!({"ie":18,"const":{"name":3,"us":[3]}}),
            json!({"ie":19,"const":{"name":4,"us":[4,3]}}),
            app(20, 19, 16),
            app(21, 20, 17),
            app(22, 21, 18),
            json!({"ie":23,"const":{"name":1,"us":[0]}}),
            definition(9, 22, 23),
            json!({"ie":24,"const":{"name":9,"us":[]}}),
            binder(25, "forallE", 24, 24),
        ],
    );
    for (body, expected) in [(4, ""), (18, "invalid")] {
        verdict(
            &append(
                &prefix,
                &[binder(26, "lam", 24, body), definition(10, 25, 26)],
            ),
            expected,
        );
    }
}
