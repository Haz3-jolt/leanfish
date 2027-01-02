use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

#[path = "cli/beta.rs"]
mod beta;
#[path = "cli/conversion.rs"]
mod conversion;
#[path = "cli/definitions.rs"]
mod definitions;
#[path = "cli/delta.rs"]
mod delta;
#[path = "cli/indexed.rs"]
mod indexed;
#[path = "cli/inductives.rs"]
mod inductives;
#[path = "cli/lets.rs"]
mod lets;
#[path = "cli/nat_mul_div.rs"]
mod nat_mul_div;
#[path = "cli/naturals.rs"]
mod naturals;
#[path = "cli/products.rs"]
mod products;
#[path = "cli/projections.rs"]
mod projections;
#[path = "cli/prop_elim.rs"]
mod prop_elim;
#[path = "cli/quotient.rs"]
mod quotient;
#[path = "cli/recursive.rs"]
mod recursive;
#[path = "cli/safety.rs"]
mod safety;
#[path = "cli/singleton.rs"]
mod singleton;
#[path = "cli/strings.rs"]
mod strings;
#[path = "cli/v31.rs"]
mod v31;
#[path = "cli/wide.rs"]
mod wide;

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

fn compare(input: &str, category: &str, lean_exit: i32) -> (String, Option<String>) {
    let reason = verdict(input, category);
    let Some(lean) = std::env::var_os("LEANFISH_TEST_LEANCHECKER") else {
        return (reason, None);
    };
    let mut child = Command::new(lean)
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
    let stdout = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8(output.stderr).unwrap();
    print!("{stdout}");
    eprint!("{stderr}");
    assert_eq!(output.status.code(), Some(lean_exit));
    (reason, Some(stdout + &stderr))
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

fn app(index: u32, function: u32, argument: u32) -> Value {
    json!({"ie":index,"app":{"fn":function,"arg":argument}})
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
fn record_keys_and_order() {
    let stream = IDENTITY
        .replace(r#""meta""#, r#""m\u0065ta""#)
        .replace(
            r#"{"in":1,"str":{"pre":0,"str":"propId"}}"#,
            r#"{ "str": {"str":"prop\u0049d","pre":0}, "\u0069n": 1 }"#,
        )
        .replace(r#""bvar":0,"ie":1"#, r#""ie":1,"bv\u0061r":0"#)
        .replace(r#""forallE""#, r#""forall\u0045""#)
        .replace(r#""thm""#, r#""th\u006d""#);
    verdict(stream.trim_end(), "");
    for suffix in [
        r#"{"num":{"i":18446744073709551615,"pre":0},"in":4}"#,
        r#"{"sort":0,"ie":7}"#,
        r#"{"lam":{"type":1,"body":2,"name":3,"binderInfo":"implicit"},"ie":7}"#,
        r#"{"app":{"arg":2,"fn":6},"ie":7}"#,
        r#"{"imax":[0,0],"il":1}"#,
    ] {
        verdict(&format!("{stream}{suffix}"), "");
    }
    for suffix in [
        r#"{"natVal":"0","ie":7}"#,
        r#"{"ie":7,"strVal":"text"}"#,
        r#"{"byteArrayVal":[],"ie":7}"#,
    ] {
        verdict(&format!("{stream}{suffix}"), "unsupported");
    }
}

#[test]
fn exactly_one_payload_and_matching_index() {
    for suffix in [
        r#"{}"#,
        r#"[7,0]"#,
        r#"{"sort":0}"#,
        r#"{"ie":7}"#,
        r#"{"ie":7,"il":1}"#,
        r#"{"il":1,"sort":0}"#,
        r#"{"str":{"pre":0,"str":"a"},"ie":7}"#,
        r#"{"ie":7,"succ":0}"#,
        r#"{"ie":7,"sort":0,"extra":null}"#,
        r#"{"ie":7,"sort":0,"i\u0065":7}"#,
        r#"{"sort":0,"ie":7,"s\u006frt":0}"#,
        r#"{"ie":7,"bvar":0,"sort":0}"#,
        r#"{"ie":7,"const":{"name":1,"us":[]},"bvar":0}"#,
        r#"{"ie":7,"app":{"fn":6,"f\u006e":6,"arg":1}}"#,
        r#"{"ie":7,"sort":0} {}"#,
        r#"{"thm":{"name":2,"levelParams":[],"type":4,"value":6,"all":[2]},"ie":7}"#,
    ] {
        verdict(&format!("{IDENTITY}{suffix}"), "malformed");
    }
}

#[test]
fn malformed_values_in_unsupported_records() {
    for suffix in [
        r#"{"natVal":0,"ie":7}"#,
        r#"{"ie":7,"natVal":1e500}"#,
        r#"{"ie":7,"const":{"name":1,"us":[],"extra":1e500}}"#,
        r#"{"ie":7,"mdata":{"expr":3,"data":"\ud800"}}"#,
        r#"{"quot":{"name":2,"levelParams":[],"type":4,"kind":1e500}}"#,
    ] {
        verdict(&format!("{IDENTITY}{suffix}"), "malformed");
    }
}

#[test]
fn dependent_application() {
    let identity = append(
        primitives(),
        &[
            app(7, 6, 2),
            app(8, 7, 1),
            binder(9, "lam", 1, 8),
            binder(10, "lam", 0, 9),
            theorem(1, 4, 10),
        ],
    );
    verdict(&identity, "");

    let mismatch = append(
        primitives(),
        &[
            json!({"ie":7,"bvar":2}),
            binder(8, "forallE", 1, 7),
            binder(9, "forallE", 0, 8),
            binder(10, "forallE", 0, 9),
            app(11, 6, 7),
            app(12, 11, 1),
            binder(13, "lam", 1, 12),
            binder(14, "lam", 0, 13),
            binder(15, "lam", 0, 14),
            theorem(1, 10, 15),
        ],
    );
    assert!(verdict(&mismatch, "invalid").contains("argument"));

    for (domain, result, category) in [(2, 7, ""), (1, 2, "invalid"), (2, 2, "invalid")] {
        let nested = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                binder(8, "forallE", domain, result),
                binder(9, "forallE", 0, 8),
                binder(10, "forallE", 0, 9),
                binder(11, "lam", 2, 1),
                binder(12, "lam", 0, 11),
                binder(13, "lam", 0, 12),
                app(14, 13, 1),
                binder(15, "lam", 0, 14),
                theorem(1, 10, 15),
            ],
        );
        verdict(&nested, category);
    }
}

#[test]
fn application_lowers_outer_reference_and_preserves_inner_binder() {
    let stream = append(
        primitives(),
        &[
            json!({"ie":7,"bvar":3}),
            binder(8, "forallE", 1, 7),
            binder(9, "forallE", 0, 8),
            binder(10, "forallE", 1, 9),
            binder(11, "forallE", 0, 10),
            binder(12, "lam", 1, 7),
            binder(13, "lam", 0, 12),
            binder(14, "lam", 2, 13),
            app(15, 14, 1),
            binder(16, "lam", 1, 15),
            binder(17, "lam", 0, 16),
            theorem(1, 11, 17),
        ],
    );
    verdict(&stream, "");
}

#[test]
fn application_operands() {
    let prefix = append(
        primitives(),
        &[
            app(7, 6, 2),
            app(8, 7, 1),
            binder(9, "lam", 0, 1),
            app(10, 9, 2),
        ],
    );
    for (function, argument, category) in [
        (7, 8, ""),
        (1, 1, "invalid"),
        (8, 1, "invalid"),
        (7, 2, "invalid"),
        (7, 6, "invalid"),
        (7, 10, "invalid"),
        (6, 10, "invalid"),
        (6, 4, "invalid"),
    ] {
        let stream = append(
            &prefix,
            &[
                app(11, function, argument),
                binder(12, "lam", 1, 11),
                binder(13, "lam", 0, 12),
                theorem(1, 4, 13),
            ],
        );
        verdict(&stream, category);
    }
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
fn universe_domains() {
    verdict(&mutated("\"levelParams\":[]", "\"levelParams\":[2]"), "");
    let levels = append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            json!({"il":2,"param":3}),
            json!({"il":3,"imax":[1,2]}),
            json!({"il":4,"max":[1,2]}),
            json!({"il":5,"succ":2}),
            json!({"il":6,"imax":[1,5]}),
            json!({"il":7,"max":[5,1]}),
            json!({"il":8,"imax":[4,0]}),
            json!({"il":9,"imax":[3,2]}),
            json!({"il":10,"succ":4}),
            json!({"il":11,"succ":1}),
            json!({"il":12,"max":[11,5]}),
            json!({"in":4,"str":{"pre":0,"str":"w"}}),
            json!({"il":13,"param":4}),
            json!({"il":14,"max":[2,13]}),
            json!({"il":15,"imax":[1,14]}),
            json!({"il":16,"imax":[1,13]}),
            json!({"il":17,"max":[3,16]}),
            json!({"il":18,"max":[1,14]}),
        ],
    );
    let check = |domain, annotation, params: &[u32], category| {
        let mut decl = theorem(1, 9, 10);
        decl["thm"]["levelParams"] = json!(params);
        verdict(
            &append(
                &levels,
                &[
                    json!({"ie":7,"sort":domain}),
                    json!({"ie":8,"sort":annotation}),
                    binder(9, "forallE", 7, 4),
                    binder(10, "lam", 8, 6),
                    decl,
                ],
            ),
            category,
        );
    };
    for (domain, annotation) in [(3, 9), (6, 7), (8, 0), (10, 12)] {
        check(domain, annotation, &[2, 3], "");
    }
    for (domain, annotation) in [(1, 2), (3, 4), (3, 0), (10, 7), (0, 5)] {
        check(domain, annotation, &[2, 3], "invalid");
    }
    check(8, 0, &[2], "invalid");
    check(0, 8, &[3], "invalid");
    check(1, 1, &[], "invalid");
    check(15, 17, &[2, 3, 4], "");
    check(18, 17, &[2, 3, 4], "invalid");
}

#[test]
fn prefix_cache_still_checks_constant_tail() {
    for (name, levels, expected) in [
        (1, json!([]), ""),
        (1, json!([0]), "invalid"),
        (2, json!([]), "invalid"),
    ] {
        verdict(
            &append(
                IDENTITY,
                &[
                    json!({"ie":7,"const":{"name":name,"us":levels}}),
                    app(8, 7, 2),
                    app(9, 8, 1),
                    binder(10, "lam", 1, 9),
                    binder(11, "lam", 0, 10),
                    theorem(2, 4, 11),
                ],
            ),
            expected,
        );
    }
}

#[test]
fn prefix_cache_universe_isolation() {
    let warm = append(
        IDENTITY,
        &[
            json!({"il":1,"param":2}),
            json!({"il":2,"imax":[1,0]}),
            json!({"ie":7,"sort":2}),
            binder(8, "forallE", 7, 3),
            binder(9, "lam", 7, 5),
            binder(10, "forallE", 0, 8),
            binder(11, "lam", 0, 9),
        ],
    );
    let mut bound = theorem(2, 10, 11);
    bound["thm"]["levelParams"] = json!([2]);
    let valid = append(&warm, &[bound]);
    verdict(&valid, "");
    for params in [json!([]), json!([3])] {
        let mut unbound = theorem(3, 10, 11);
        unbound["thm"]["levelParams"] = params;
        assert!(verdict(&append(&valid, &[unbound]), "invalid").contains("unbound universe"));
    }
}

#[test]
fn universe_scope_and_references() {
    let prefix = append(
        primitives(),
        &[
            json!({"in":4,"str":{"pre":0,"str":"P"}}),
            json!({"il":1,"param":4}),
            json!({"il":2,"imax":[1,0]}),
            json!({"ie":7,"sort":2}),
            binder(8, "forallE", 7, 3),
            binder(9, "lam", 7, 5),
        ],
    );
    let mut decl = theorem(1, 8, 9);
    decl["thm"]["levelParams"] = json!([2]);
    let valid = append(&prefix, &[decl.clone()]);
    verdict(&valid, "");
    verdict(&append(&valid, &[theorem(3, 8, 9)]), "invalid");
    for params in [json!([2, 4]), json!([0]), json!([5])] {
        decl["thm"]["levelParams"] = params;
        verdict(&append(&prefix, &[decl.clone()]), "malformed");
    }
    for bad in [
        json!({"il":3,"imax":[3,0]}),
        json!({"il":3,"imax":[0,4]}),
        json!({"il":3,"imax":[0]}),
        json!({"il":3,"max":[1,0,1]}),
        json!({"il":2,"param":2}),
        json!({"il":3,"param":0}),
        json!({"il":4,"succ":0}),
        json!({"ie":10,"sort":3}),
    ] {
        verdict(&append(&valid, &[bad]), "malformed");
    }
    verdict(
        &append(primitives(), &[json!({"il":1,"succ":0})]),
        "malformed",
    );
}

#[test]
fn universe_application() {
    let levels = append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            json!({"il":2,"succ":1}),
            json!({"il":3,"succ":0}),
            json!({"ie":7,"sort":1}),
            json!({"ie":8,"sort":2}),
            json!({"ie":9,"bvar":2}),
            json!({"ie":10,"bvar":3}),
            binder(11, "forallE", 1, 4),
            binder(12, "forallE", 7, 11),
            binder(13, "lam", 1, 9),
        ],
    );
    let mut decl = theorem(1, 12, 21);
    decl["thm"]["levelParams"] = json!([2]);
    for (level, argument, expected) in [
        (1, 10, ""),
        (2, 10, "invalid"),
        (2, 0, "invalid"),
        (3, 0, "invalid"),
    ] {
        verdict(
            &append(
                &levels,
                &[
                    json!({"ie":14,"sort":level}),
                    binder(15, "lam", 14, 13),
                    app(16, 15, argument),
                    app(17, 16, 9),
                    binder(18, "lam", 1, 17),
                    binder(19, "lam", 0, 18),
                    binder(20, "lam", 1, 19),
                    binder(21, "lam", 7, 20),
                    decl.clone(),
                ],
            ),
            expected,
        );
    }
    decl["thm"]["type"] = json!(14);
    decl["thm"]["value"] = json!(15);
    verdict(
        &append(
            &levels,
            &[binder(14, "forallE", 7, 3), binder(15, "lam", 7, 5), decl],
        ),
        "invalid",
    );
}

#[test]
fn polymorphic_constant_boundary() {
    let prefix = append(
        &mutated("\"levelParams\":[]", "\"levelParams\":[2]"),
        &[
            json!({"il":1,"succ":0}),
            json!({"il":2,"param":2}),
            json!({"il":3,"imax":[2,0]}),
        ],
    );
    for (args, category) in [
        (json!([1]), ""),
        (json!([]), "invalid"),
        (json!([1, 0]), "invalid"),
        (json!([2]), "invalid"),
        (json!([3]), "invalid"),
        (json!([4]), "malformed"),
    ] {
        let reference = json!({"ie":7,"const":{"name":1,"us":args}});
        verdict(&append(&prefix, &[reference, theorem(3, 4, 7)]), category);
    }
}

#[test]
fn checked_constant_order_and_stream() {
    let reference = json!({"ie":7,"const":{"name":1,"us":[]}});
    let alias = theorem(3, 4, 7);
    let source = theorem(1, 4, 6);
    let prefix = append(primitives(), &[reference]);
    verdict(
        &append(&prefix, &[alias.clone(), source.clone()]),
        "invalid",
    );
    verdict(&append(&prefix, &[theorem(1, 4, 7)]), "invalid");
    verdict(
        &append(&prefix, &[theorem(1, 4, 1), alias.clone()]),
        "invalid",
    );
    let valid = append(&prefix, &[source, alias]);
    verdict(&valid, "");
    verdict(&append(&valid, &[theorem(2, 4, 1)]), "invalid");
    verdict(&format!("{valid}{{"), "malformed");
    for constant in [
        json!({"name":4,"us":[]}),
        json!({"name":1,"us":[1]}),
        json!({"name":1,"us":[],"extra":0}),
    ] {
        verdict(
            &append(IDENTITY, &[json!({"ie":7,"const":constant})]),
            "malformed",
        );
    }
}

#[test]
fn constant_matches_inline_proof_under_simultaneous_substitution() {
    let mut source = theorem(1, 10, 12);
    source["thm"]["levelParams"] = json!([2, 3]);
    let prefix = append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            json!({"il":2,"param":3}),
            json!({"il":3,"succ":1}),
            json!({"ie":7,"sort":1}),
            json!({"ie":8,"sort":2}),
            binder(9, "forallE", 8, 4),
            binder(10, "forallE", 7, 9),
            binder(11, "lam", 8, 6),
            binder(12, "lam", 7, 11),
            source,
            json!({"ie":13,"sort":3}),
            json!({"ie":14,"const":{"name":1,"us":[2,3]}}),
            binder(15, "lam", 13, 6),
            binder(16, "lam", 8, 15),
        ],
    );
    for (outer, inner, expected) in [
        (8, 13, ""),
        (7, 13, "invalid"),
        (8, 8, "invalid"),
        (13, 8, "invalid"),
    ] {
        for proof in [14, 16] {
            let mut target = theorem(2, 18, proof);
            target["thm"]["levelParams"] = json!([2, 3]);
            verdict(
                &append(
                    &prefix,
                    &[
                        binder(17, "forallE", inner, 4),
                        binder(18, "forallE", outer, 17),
                        target,
                    ],
                ),
                expected,
            );
        }
    }
}

#[test]
fn checked_poly_id_reference() {
    let mut poly_id = theorem(1, 14, 18);
    poly_id["thm"]["levelParams"] = json!([2, 3, 4]);
    let prefix = append(
        primitives(),
        &[
            json!({"in":4,"str":{"pre":0,"str":"w"}}),
            json!({"il":1,"param":2}),
            json!({"il":2,"param":3}),
            json!({"il":3,"param":4}),
            json!({"il":4,"max":[2,3]}),
            json!({"il":5,"imax":[1,4]}),
            json!({"il":6,"succ":1}),
            json!({"il":7,"succ":0}),
            json!({"ie":7,"sort":5}),
            json!({"ie":8,"sort":6}),
            json!({"ie":9,"sort":2}),
            json!({"ie":10,"sort":7}),
            binder(11, "forallE", 9, 4),
            binder(12, "forallE", 8, 11),
            binder(13, "forallE", 1, 12),
            binder(14, "forallE", 7, 13),
            binder(15, "lam", 9, 6),
            binder(16, "lam", 8, 15),
            binder(17, "lam", 1, 16),
            binder(18, "lam", 7, 17),
            poly_id,
            binder(19, "forallE", 10, 4),
            json!({"ie":20,"bvar":2}),
        ],
    );
    for (level, expected) in [(0, ""), (7, "invalid"), (1, "invalid")] {
        verdict(
            &append(
                &prefix,
                &[
                    json!({"ie":21,"const":{"name":1,"us":[level,0,0]}}),
                    app(22, 21, 2),
                    app(23, 22, 1),
                    app(24, 23, 20),
                    app(25, 24, 2),
                    app(26, 25, 2),
                    app(27, 26, 1),
                    binder(28, "lam", 1, 27),
                    binder(29, "lam", 0, 28),
                    binder(30, "lam", 10, 29),
                    theorem(2, 19, 30),
                ],
            ),
            expected,
        );
    }
}

#[test]
fn checked_constant_proposition_argument() {
    for (domain, body, expected) in [(1, 2, ""), (1, 1, "invalid"), (2, 2, "invalid")] {
        verdict(
            &append(
                IDENTITY,
                &[
                    json!({"ie":7,"bvar":2}),
                    binder(8, "forallE", 2, 7),
                    binder(9, "forallE", 3, 8),
                    binder(10, "forallE", 0, 9),
                    json!({"ie":11,"const":{"name":1,"us":[]}}),
                    binder(12, "forallE", domain, body),
                    app(13, 11, 12),
                    binder(14, "lam", 0, 13),
                    theorem(3, 10, 14),
                ],
            ),
            expected,
        );
    }
}

#[test]
fn proposition_arrow_lifts_both_endpoints() {
    for (result, expected) in [(7, ""), (8, "invalid")] {
        verdict(
            &append(
                primitives(),
                &[
                    json!({"ie":7,"bvar":2}),
                    json!({"ie":8,"bvar":3}),
                    binder(9, "forallE", 2, 2),
                    binder(10, "forallE", 7, result),
                    binder(11, "forallE", 9, 10),
                    binder(12, "forallE", 0, 11),
                    binder(13, "forallE", 0, 12),
                    app(14, 2, 1),
                    binder(15, "lam", 7, 14),
                    binder(16, "lam", 9, 15),
                    binder(17, "lam", 0, 16),
                    binder(18, "lam", 0, 17),
                    theorem(1, 13, 18),
                ],
            ),
            expected,
        );
    }
}

#[test]
fn singleton_group_uses_canonical_names() {
    let prefix = append(
        primitives(),
        &[json!({"in":4,"str":{"pre":0,"str":"propId"}})],
    );
    for (members, expected) in [
        (json!([4]), ""),
        (json!([1, 4]), "malformed"),
        (json!([2]), "malformed"),
        (json!([5]), "malformed"),
        (json!([2, 4]), "unsupported"),
    ] {
        let mut decl = theorem(1, 4, 6);
        decl["thm"]["all"] = members;
        verdict(&append(&prefix, &[decl]), expected);
    }
}

#[test]
fn unsupported_rules() {
    verdict(&mutated("\"all\":[1]", "\"all\":[1,2]"), "unsupported");
    let product_argument = append(primitives(), &[app(7, 6, 4), theorem(1, 4, 7)]);
    verdict(&product_argument, "invalid");
}

#[test]
fn product_domain_mismatched_lambda() {
    verdict(
        &append(
            primitives(),
            &[binder(7, "forallE", 4, 4), theorem(1, 7, 6)],
        ),
        "invalid",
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
}

#[test]
fn application_records() {
    verdict(&append(IDENTITY, &[app(7, 6, 4)]), "");
    for broken in [
        app(7, 7, 4),
        app(7, 6, 7),
        json!({"ie":7,"app":{"fn":6,"arg":4,"extra":0}}),
        json!({"ie":7,"app":{"fn":6}}),
        json!({"ie":7,"app":[6,4]}),
    ] {
        verdict(&append(IDENTITY, &[broken]), "malformed");
    }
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
                          "hints":"abbrev","safety":"unsafe","all":[2]}}),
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
                "ctors":[{"name":2,"levelParams":[],"type":0,"induct":1,"cidx":0,
                          "numParams":0,"numFields":0,"isUnsafe":false}],
                "recs":[{"name":4,"levelParams":[],"type":7,"all":[1],"numParams":0,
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
    let group_prefix = append(
        IDENTITY,
        &[
            json!({"in":4,"str":{"pre":1,"str":"rec"}}),
            binder(7, "forallE", 0, 4),
        ],
    );
    for (record, references) in cases {
        let (prefix, missing) = if record.get("inductive").is_some() {
            (group_prefix.as_str(), 8)
        } else {
            (IDENTITY, 7)
        };
        let expected = if record.get("inductive").is_some() {
            "invalid"
        } else {
            "unsupported"
        };
        verdict(&append(prefix, std::slice::from_ref(record)), expected);
        for path in *references {
            let mut broken = record.clone();
            *broken.pointer_mut(path).unwrap() = json!(missing);
            verdict(&append(prefix, &[broken]), "malformed");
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
            "\"format\":{\"version\":\"3.1.1\"",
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
