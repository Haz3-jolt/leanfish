use super::{Value, append, json, verdict};
use leanfish::CheckError;
use std::path::PathBuf;

#[path = "../../src/kernel/unit_like.rs"]
mod decision;
#[path = "../fixtures/unit_types.rs"]
mod fixture;
use fixture::*;

fn regenerated() -> Option<PathBuf> {
    std::env::var_os("LEANFISH_UNIT_LIKE_DIR").map(PathBuf::from)
}

#[test]
fn unit_like_differential() {
    let mut expected = String::new();
    for (name, ty, lean) in [
        ("emptyFields", UNIT, true),
        ("flagControl", record(&[BOOL]), false),
        ("dependentControl", DEPENDENT, true),
        ("nestedControl", CERTIFIED, true),
        ("resultControl", Ty::Pi(&UNIT, &BOOL), false),
        ("indexControl", INDEXED, false),
        ("noEtaControl", NO_ETA, false),
    ] {
        expected.push_str(&format!("{name} {lean}\n"));
        let result = compare(&[ty, ty], 0, 1);
        if ty == INDEXED {
            assert!(matches!(result, Err(CheckError::Unsupported(_))));
        } else {
            assert_eq!(result, Ok(lean), "{name}");
        }
    }
    if let Some(dir) = regenerated() {
        assert_eq!(
            std::fs::read_to_string(dir.join("kernel.txt")).unwrap(),
            expected
        );
    }
}

fn change_conclusion(control: &str) -> String {
    let mut records: Vec<Value> = control
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let variable = |index| records.iter().find(|row| row["bvar"] == index).unwrap()["ie"].clone();
    let (predicate, left, right) = (variable(3), variable(2), variable(1));
    let result = records
        .iter_mut()
        .rev()
        .find(|row| row.get("app").is_some())
        .unwrap();
    assert_eq!(result["app"], json!({"fn":predicate,"arg":left}));
    result["app"]["arg"] = right;
    append("", &records)
}

#[test]
fn unit_like_release_boundary() {
    let header = super::IDENTITY.split_inclusive('\n').next().unwrap();
    for name in ["U", "FreshName"] {
        let prefix = append(
            header,
            &[
                json!({"in":1,"str":{"pre":0,"str":name}}),
                json!({"il":1,"succ":0}),
                json!({"ie":0,"sort":1}),
                json!({"in":2,"str":{"pre":1,"str":"star"}}),
                json!({"ie":1,"const":{"name":1,"us":[]}}),
            ],
        );
        assert_eq!(
            verdict(&prefix, "malformed"),
            "malformed: no checked declaration\n"
        );
    }
    if let Some(dir) = regenerated() {
        let shape = "unsupported: structure shape\n";
        let product = "unsupported: constant in scoped product\n";
        for (name, checked_groups, expected) in [
            ("emptyFields", 1, product),
            ("dependent", 1, shape),
            ("nested", 3, shape),
            ("flagControl", 1, shape),
            ("resultControl", 2, product),
            ("indexControl", 1, shape),
            ("noEtaControl", 1, shape),
        ] {
            let decline = |input: &str| {
                assert_eq!(verdict(input, "unsupported"), expected, "{name}");
            };
            let stream = std::fs::read_to_string(dir.join(format!("{name}.ndjson"))).unwrap();
            let mut end = 0;
            let mut groups = stream.split_inclusive('\n').filter_map(|line| {
                end += line.len();
                let record: Value = serde_json::from_str(line).unwrap();
                record.get("inductive").map(|_| &stream[..end])
            });
            for _ in 0..checked_groups {
                verdict(groups.next().unwrap(), "");
            }
            if expected == shape {
                decline(groups.next().unwrap());
            } else {
                assert!(groups.next().is_none(), "{name}");
                let (prefix, theorem) = stream.trim_end().rsplit_once('\n').unwrap();
                let record: Value = serde_json::from_str(theorem).unwrap();
                assert!(record.get("thm").is_some(), "{name}");
                verdict(prefix, "");
            }
            decline(&stream);
            let renamed = stream.replace(name, "anotherTheorem");
            assert_ne!(stream, renamed);
            decline(&renamed);
            if name.ends_with("Control") {
                decline(&change_conclusion(&renamed));
            }
        }
    }
}
