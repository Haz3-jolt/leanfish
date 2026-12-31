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
