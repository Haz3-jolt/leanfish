use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

const IDENTITY: &str = include_str!("fixtures/identity.ndjson");

fn verdict(input: &str, category: &str) -> String {
    let executable = std::env::var_os("LEANFISH_TEST_BIN")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_leanfish").into());
    let mut child = Command::new(executable)
        .env_clear()
        .env("PATH", "")
        .stdin(Stdio::piped())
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
    let stderr = String::from_utf8(output.stderr).unwrap();
    let code = match category {
        "" => 0,
        "malformed" | "invalid" => 1,
        "unsupported" => 2,
        _ => unreachable!(),
    };
    assert_eq!(output.status.code(), Some(code), "{input}\n{stderr}");
    assert!(!stderr.contains("panicked"));
    if code == 0 {
        assert!(stderr.is_empty(), "{stderr}");
    } else {
        assert!(stderr.starts_with(&format!("{category}:")), "{stderr}");
    }
    stderr
}

fn primitives() -> &'static str {
    IDENTITY.split_once("{\"thm\"").unwrap().0
}

fn mutated(before: &str, after: &str) -> String {
    assert!(IDENTITY.contains(before));
    IDENTITY.replacen(before, after, 1)
}

fn theorem(name: u32, ty: u32, value: u32) -> Value {
    json!({"thm":{"all":[name],"levelParams":[],"name":name,"type":ty,"value":value}})
}

fn binder(index: u32, kind: &str, domain: u32, body: u32) -> Value {
    json!({"ie":index,kind:{"binderInfo":"implicit","name":0,"type":domain,"body":body}})
}

fn append(prefix: &str, records: &[Value]) -> String {
    let mut stream = prefix.to_owned();
    for record in records {
        stream.push_str(&record.to_string());
        stream.push('\n');
    }
    stream
}

#[test]
fn identity_stdin() {
    verdict(IDENTITY, "");
}

#[test]
fn accepts_other_derivations() {
    verdict(
        &IDENTITY
            .replace("propId", "another")
            .replace("\"P\"", "\"Q\"")
            .replace("\"h\"", "\"proof\""),
        "",
    );
    let outer = append(
        primitives(),
        &[
            json!({"ie":7,"bvar":2}),
            binder(8, "forallE", 2, 7),
            binder(9, "forallE", 1, 8),
            binder(10, "forallE", 0, 9),
            json!({"ie":11,"bvar":1}),
            binder(12, "lam", 11, 2),
            binder(13, "lam", 1, 12),
            binder(14, "lam", 0, 13),
            theorem(1, 10, 14),
        ],
    );
    verdict(&outer, "");
}

#[test]
fn wrong_proof_type() {
    let stream = append(
        primitives(),
        &[
            binder(7, "forallE", 2, 2),
            binder(8, "forallE", 0, 7),
            binder(9, "forallE", 0, 8),
            binder(10, "lam", 2, 1),
            binder(11, "lam", 0, 10),
            binder(12, "lam", 0, 11),
            theorem(1, 9, 12),
        ],
    );
    verdict(&stream, "invalid");
}

#[test]
fn wrong_lambda_domain() {
    verdict(&mutated(r#""type":1}}"#, r#""type":0}}"#), "invalid");
}

#[test]
fn proof_variable_is_not_a_proposition() {
    verdict(&mutated(r#""body":2"#, r#""body":1"#), "invalid");
}

#[test]
fn out_of_scope() {
    verdict(
        &append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                binder(8, "lam", 1, 7),
                binder(9, "lam", 0, 8),
                theorem(1, 4, 9),
            ],
        ),
        "invalid",
    );
}

#[test]
fn shared_variable_escapes_scope() {
    let error = verdict(&append(IDENTITY, &[theorem(2, 1, 6)]), "invalid");
    assert!(error.contains("unbound proposition variable"), "{error}");
}

#[test]
fn metadata_does_not_supply_a_verdict() {
    let stream = IDENTITY
        .replace("lean4export", "other")
        .replace("4b0b4e96", "ffffffff");
    verdict(&stream, "");
    verdict(&append(&stream, &[theorem(2, 4, 1)]), "invalid");
}

#[test]
fn unsupported_rules() {
    verdict(
        &mutated("\"levelParams\":[]", "\"levelParams\":[2]"),
        "unsupported",
    );
    verdict(&mutated("\"all\":[1]", "\"all\":[1,2]"), "unsupported");
    verdict(
        &append(IDENTITY, &[json!({"il":1,"succ":0})]),
        "unsupported",
    );
    verdict(
        &append(
            primitives(),
            &[binder(7, "forallE", 4, 4), theorem(1, 7, 6)],
        ),
        "unsupported",
    );
}

fn axiom() -> Value {
    json!({"axiom":{"name":2,"levelParams":[],"type":4,"isUnsafe":false}})
}

#[test]
fn unsupported_axiom() {
    verdict(&append(primitives(), &[axiom()]), "unsupported");
}

#[test]
fn unsupported_after_valid() {
    verdict(&append(IDENTITY, &[axiom()]), "unsupported");
    verdict(
        &append(IDENTITY, &[json!({"ie":7,"app":{"fn":6,"arg":4}})]),
        "unsupported",
    );
}

#[test]
fn truncated_stream() {
    verdict(&IDENTITY[..IDENTITY.len() - 2], "malformed");
    verdict(&format!("{IDENTITY}{{\"thm\":"), "malformed");
}

#[test]
fn bad_references() {
    let cases: &[(Value, &[&str])] = &[
        (
            json!({"ie":7,"app":{"fn":6,"arg":4}}),
            &["/app/fn", "/app/arg"],
        ),
        (
            json!({"ie":7,"const":{"name":1,"us":[0]}}),
            &["/const/name", "/const/us/0"],
        ),
        (
            json!({"ie":7,"letE":{"name":2,"type":4,"value":6,"body":1,"nondep":false}}),
            &["/letE/name", "/letE/type", "/letE/value", "/letE/body"],
        ),
        (
            json!({"ie":7,"proj":{"typeName":1,"idx":9,"struct":6}}),
            &["/proj/typeName", "/proj/struct"],
        ),
        (
            json!({"ie":7,"mdata":{"expr":6,"data":{}}}),
            &["/mdata/expr"],
        ),
        (
            json!({"def":{"name":2,"levelParams":[3],"type":4,"value":6,
                          "hints":"abbrev","safety":"safe","all":[2]}}),
            &[
                "/def/name",
                "/def/levelParams/0",
                "/def/type",
                "/def/value",
                "/def/all/0",
            ],
        ),
        (
            json!({"opaque":{"name":2,"levelParams":[],"type":4,"value":6,
                             "isUnsafe":false,"all":[2]}}),
            &["/opaque/value", "/opaque/all/0"],
        ),
        (
            json!({"quot":{"name":2,"levelParams":[3],"type":4,"kind":"type"}}),
            &["/quot/name", "/quot/levelParams/0", "/quot/type"],
        ),
        (
            json!({"inductive":{
                "types":[{"name":1,"levelParams":[],"type":0,"all":[1],"ctors":[2],
                          "numParams":0,"numIndices":0,"numNested":0,"isRec":false,
                          "isUnsafe":false,"isImpredicative":true,"isK":true,
                          "hasProjections":false,"hasEta":false,"hasLargeElim":true}],
                "ctors":[{"name":2,"levelParams":[],"type":4,"induct":1,"cidx":0,
                          "numParams":0,"numFields":0,"isUnsafe":false}],
                "recs":[{"name":3,"levelParams":[],"type":4,"all":[1],"numParams":0,
                         "numIndices":0,"numMotives":1,"numMinors":1,"k":true,"isUnsafe":false,
                         "rules":[{"ctor":2,"nfields":0,"rhs":6}]}]
            }}),
            &[
                "/inductive/types/0/name",
                "/inductive/types/0/all/0",
                "/inductive/types/0/ctors/0",
                "/inductive/ctors/0/type",
                "/inductive/ctors/0/induct",
                "/inductive/recs/0/name",
                "/inductive/recs/0/all/0",
                "/inductive/recs/0/rules/0/ctor",
                "/inductive/recs/0/rules/0/rhs",
            ],
        ),
    ];
    for (record, references) in cases {
        verdict(
            &append(IDENTITY, std::slice::from_ref(record)),
            "unsupported",
        );
        for path in *references {
            let mut broken = record.clone();
            *broken.pointer_mut(path).unwrap() = json!(7);
            verdict(&append(IDENTITY, &[broken]), "malformed");
        }
    }
    for record in [
        json!({"il":1,"succ":1}),
        json!({"il":1,"max":[0,2]}),
        json!({"il":1,"param":4}),
        json!({"ie":7,"sort":4294967295u32}),
        json!({"in":4,"num":{"pre":4,"i":0}}),
    ] {
        verdict(&append(IDENTITY, &[record]), "malformed");
    }
    for (before, after) in [
        ("\"pre\":0", "\"pre\":2"),
        ("\"name\":3", "\"name\":4"),
        ("\"sort\":0", "\"sort\":1"),
        ("\"body\":2", "\"body\":4"),
        ("\"value\":6", "\"value\":4294967295"),
        ("\"all\":[1]", "\"all\":[1,7]"),
    ] {
        verdict(&mutated(before, after), "malformed");
    }
}

#[test]
fn invalid_table_indices() {
    for bad in ["0", "3", "-1", "4294967296", "18446744073709551616", "1.0"] {
        verdict(&mutated("\"ie\":1", &format!("\"ie\":{bad}")), "malformed");
        verdict(&mutated("\"in\":1", &format!("\"in\":{bad}")), "malformed");
        verdict(
            &format!("{IDENTITY}{{\"il\":{bad},\"succ\":0}}"),
            "malformed",
        );
    }
}

#[test]
fn invalid_header() {
    verdict(IDENTITY.split_once('\n').unwrap().1, "malformed");
    verdict(&mutated("\"lean\"", "\"other\""), "malformed");
    verdict(
        &mutated(
            "\"format\":{\"version\":\"3.2.0\"",
            "\"format\":{\"version\":\"3.1.0\"",
        ),
        "unsupported",
    );
    verdict(&format!("{IDENTITY}{IDENTITY}"), "malformed");
}

#[test]
fn malformed_fields() {
    for (before, after) in [
        ("default", "unknown"),
        ("\"bvar\":0", "\"bvar\":1,\"bvar\":0"),
        ("\"all\":[1]", "\"all\":[2]"),
        ("\"all\":[1]", "\"all\":[]"),
        ("\"levelParams\":[]", "\"extra\":true,\"levelParams\":[]"),
        (r#"{"pre":0,"str":"P"}"#, r#"[0,"P"]"#),
    ] {
        verdict(&mutated(before, after), "malformed");
    }
}

#[test]
fn no_checked_declaration() {
    verdict("", "malformed");
    verdict(primitives(), "malformed");
}

#[test]
fn invalid_after_valid() {
    verdict(
        &append(
            IDENTITY,
            &[
                binder(7, "lam", 1, 2),
                binder(8, "lam", 0, 7),
                theorem(2, 4, 8),
            ],
        ),
        "invalid",
    );
}

#[test]
fn multiple_valid_theorems() {
    verdict(&append(IDENTITY, &[theorem(2, 4, 6)]), "");
}

#[test]
fn duplicate_theorem_name() {
    verdict(&append(IDENTITY, &[theorem(1, 4, 6)]), "invalid");
    verdict(
        &append(
            IDENTITY,
            &[
                json!({"in":4,"str":{"pre":0,"str":"propId"}}),
                theorem(4, 4, 6),
            ],
        ),
        "invalid",
    );
}
