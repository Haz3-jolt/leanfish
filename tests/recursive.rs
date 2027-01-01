#[path = "../examples/recursive/main.rs"]
mod recursive;

use leanfish::CheckError::{Invalid, Unsupported};
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

const EXPORT: &str = include_str!("fixtures/recursive.ndjson");

fn validate(input: &str) -> Result<(usize, usize), leanfish::CheckError> {
    let result = recursive::validate(input.as_bytes());
    if let Some(binary) = std::env::var_os("LEANFISH_RECURSIVE_BIN") {
        let mut child = Command::new(binary)
            .env_clear()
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
        let code = match result {
            Ok(_) => 0,
            Err(Unsupported(_)) => 2,
            Err(_) => 1,
        };
        assert_eq!(output.status.code(), Some(code), "{output:?}");
    }
    result
}

fn mutate(key: &str, id: usize, path: &str, replacement: Value) -> leanfish::CheckError {
    let mut input = String::new();
    let mut changed = false;
    for line in EXPORT.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        if record.pointer(key) == Some(&json!(id)) {
            let value = record.pointer_mut(path).unwrap();
            assert_ne!(*value, replacement);
            *value = replacement.clone();
            changed = true;
        }
        input.push_str(&record.to_string());
        input.push('\n');
    }
    assert!(changed);
    validate(&input).unwrap_err()
}

#[test]
fn independent_families_and_folds_reach_the_kernel() {
    assert_eq!(validate(EXPORT), Ok((3, 2)));
    let renamed = EXPORT.replace("Tally", "Height").replace("Strand", "Spine");
    assert_eq!(validate(&renamed), Ok((3, 2)));
    let first = EXPORT.split_once("{\"in\":12,").unwrap().0;
    assert_eq!(validate(first), Ok((1, 0)));
    let repeated = format!("{EXPORT}{}\n", EXPORT.lines().last().unwrap());
    assert_eq!(validate(&repeated), Err(Invalid("repeated group name")));
    for valid in [EXPORT, &renamed] {
        leanfish::check_export(valid.as_bytes()).unwrap();
    }
    for (from, to) in [
        (r#""arg":48,"fn":46"#, r#""arg":5,"fn":46"#),
        (r#""arg":8,"fn":43"#, r#""arg":12,"fn":43"#),
    ] {
        let forged = EXPORT.replace(from, to);
        assert!(matches!(
            leanfish::check_export(forged.as_bytes()),
            Err(Invalid(_))
        ));
    }
}

#[test]
fn positivity_and_uniform_constructor_results() {
    let owner = "/inductive/types/0/name";
    let negative = EXPORT
        .replacen(
            "{\"inductive\":",
            concat!(
                r#"{"ie":36,"forallE":{"binderInfo":"default","name":4,"type":2,"body":1}}"#,
                "\n",
                "{\"inductive\":"
            ),
            1,
        )
        .replacen("\"type\":2}", "\"type\":36}", 1);
    assert_eq!(
        validate(&negative),
        Err(Invalid("negative recursive occurrence"))
    );
    assert!(matches!(
        mutate("/ie", 2, "/forallE/body", json!(0)),
        Invalid(_)
    ));
    assert!(matches!(
        mutate("/ie", 60, "/app/arg", json!(5)),
        Invalid(_)
    ));
    assert!(matches!(
        mutate("/ie", 61, "/app/arg", json!(12)),
        Invalid(_)
    ));
    assert!(matches!(
        mutate("/ie", 64, "/forallE/type", json!(0)),
        Invalid(_)
    ));
    assert!(matches!(
        mutate("/ie", 57, "/const/us", json!([3])),
        Invalid(_)
    ));
    let swapped = EXPORT
        .replace(r#""arg":12,"fn":131"#, r#""arg":5,"fn":131"#)
        .replace(r#""arg":5,"fn":137"#, r#""arg":12,"fn":137"#);
    assert_eq!(validate(&swapped), Err(Invalid("nonuniform field")));
    for (path, value) in [
        ("/inductive/types/0/isRec", json!(false)),
        ("/inductive/types/0/hasLargeElim", json!(false)),
        ("/inductive/ctors/1/numFields", json!(0)),
        ("/inductive/ctors/1/isUnsafe", json!(true)),
        ("/inductive/ctors/1/induct", json!(2)),
        ("/inductive/recs/0/name", json!(5)),
        ("/inductive/recs/0/numIndices", json!(1)),
        ("/inductive/recs/0/k", json!(true)),
        ("/inductive/recs/0/numMotives", json!(2)),
        ("/inductive/recs/0/levelParams", json!([6, 6])),
    ] {
        assert!(matches!(mutate(owner, 32, path, value), Invalid(_)));
    }
}

#[test]
fn derive_eliminator_rules_and_fold_bodies() {
    for (id, path, value) in [
        (3, "/sort", 0),
        (9, "/app/fn", 5),
        (17, "/app/arg", 8),
        (30, "/app/arg", 12),
        (32, "/lam/type", 0),
        (49, "/app/arg", 5),
        (95, "/app/arg", 12),
        (97, "/app/arg", 12),
        (98, "/app/arg", 5),
        (118, "/app/arg", 12),
        (196, "/app/arg", 5),
        (198, "/app/arg", 8),
    ] {
        assert!(
            matches!(mutate("/ie", id, path, json!(value)), Invalid(_)),
            "{id}"
        );
    }
    let owner = "/inductive/types/0/name";
    for (path, value) in [
        ("/inductive/recs/0/rules/1/rhs", 24),
        ("/inductive/recs/0/rules/1/ctor", 2),
        ("/inductive/recs/0/rules/1/nfields", 0),
    ] {
        assert!(matches!(mutate(owner, 1, path, json!(value)), Invalid(_)));
    }
}

#[test]
fn decline_outside_bounded_direct_fragment() {
    let owner = "/inductive/types/0/name";
    for path in [
        "/inductive/types/0/numNested",
        "/inductive/types/0/numIndices",
    ] {
        assert!(matches!(mutate(owner, 1, path, json!(1)), Unsupported(_)));
    }
    assert!(matches!(
        mutate(owner, 1, "/inductive/types", json!([{}, {}])),
        Unsupported(_)
    ));
    assert!(matches!(
        mutate("/ie", 62, "/forallE/type", json!(56)),
        Unsupported(_)
    ));
    assert_eq!(
        mutate("/ie", 60, "/app/arg", json!(58)),
        Unsupported("nested field")
    );
    let (prefix, rest) = EXPORT.split_once("{\"inductive\":").unwrap();
    let mut deep = prefix.to_owned();
    for index in 36..1036 {
        let body = if index == 36 { 1 } else { index - 1 };
        deep += &format!(
            "{}\n",
            json!({"ie":index,"forallE":{"binderInfo":"default","name":0,"type":1,"body":body}})
        );
    }
    deep += "{\"inductive\":";
    deep += &rest.replacen("\"type\":2}", "\"type\":1035}", 1);
    assert_eq!(validate(&deep), Err(Unsupported("constructor field bound")));
    assert_eq!(
        recursive::validate(&vec![b' '; (1 << 20) + 1][..]),
        Err(Unsupported("probe size"))
    );
    for malformed in [
        EXPORT.replace("\"ie\":1}", "\"ie\":0,\"ie\":1}"),
        format!("{EXPORT}{{"),
        EXPORT.replace("\"body\":1,\"name\":4", "\"body\":2,\"name\":4"),
    ] {
        assert!(validate(&malformed).is_err());
    }
}
