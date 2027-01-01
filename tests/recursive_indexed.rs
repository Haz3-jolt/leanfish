#[path = "../examples/recursive_indexed/main.rs"]
pub mod indexed;

use indexed::validate;
use leanfish::CheckError::{Invalid, Malformed, Unsupported};
use serde_json::{Value, json};
use std::path::PathBuf;

const SHIFT: &str = include_str!("fixtures/recursive-indexed.ndjson");
const CARRY: &str = include_str!("fixtures/recursive-indexed-dependent.ndjson");

fn edit(input: &str, change: impl FnOnce(&mut Vec<Value>)) -> String {
    let mut records = input
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    change(&mut records);
    records
        .into_iter()
        .map(|record| format!("{record}\n"))
        .collect()
}

fn expr(records: &mut [Value], id: usize) -> &mut Value {
    records
        .iter_mut()
        .find(|record| record["ie"] == id)
        .unwrap()
}

fn change(input: &str, id: usize, path: &str, value: Value) -> String {
    edit(input, |records| {
        let old = expr(records, id).pointer_mut(path).unwrap();
        assert_ne!(*old, value);
        *old = value;
    })
}

fn variant(field: bool, applications: &[(usize, usize)]) -> String {
    edit(SHIFT, |records| {
        let mut group = records.pop().unwrap();
        let mut last = 40;
        for &(function, argument) in applications {
            last += 1;
            records.push(json!({"ie":last,"app":{"fn":function,"arg":argument}}));
        }
        for id in 11..=14 {
            let mut binder = expr(records, id).clone();
            let edge = if field && id == 11 { "type" } else { "body" };
            binder["forallE"][edge] = json!(last);
            last += 1;
            binder["ie"] = json!(last);
            records.push(binder);
        }
        group["inductive"]["ctors"][0]["type"] = json!(last);
        records.push(group);
    })
}

fn adverse(case: &str, input: String, reason: &'static str, release_reason: &'static str) {
    assert_eq!(validate(input.as_bytes()).unwrap_err(), Invalid(reason));
    assert_eq!(
        leanfish::check_export(input.as_bytes()),
        Err(Invalid(release_reason))
    );
    save_case(case, input);
}

fn save_case(case: &str, input: String) {
    if let Some(dir) = std::env::var_os("LEANFISH_INDEXED_CASES") {
        std::fs::write(PathBuf::from(dir).join(case), input).unwrap();
    }
}

#[test]
fn changing_indices_are_legal() {
    let checked = validate(SHIFT.as_bytes()).unwrap();
    let step = &checked[0];
    assert_eq!(step.recursive_fields.len(), 1);
    assert_eq!(step.recursive_fields[0].0, 2);
    assert_eq!(step.recursive_fields[0].1.indices, [2]);
    assert_eq!(step.result.indices, [1]);
    let checked = validate(CARRY.as_bytes()).unwrap();
    assert!(checked[0].recursive_fields.is_empty());
    assert_eq!(checked[1].recursive_fields[0].1.indices, [0, 2]);
    assert_eq!(checked[1].result.indices, [1, 3]);
}

#[test]
fn reject_nonuniform_result_parameter() {
    adverse(
        "result-parameter",
        variant(false, &[(5, 4)]),
        "nonuniform parameter",
        "inductive eliminator or rule",
    );
}

#[test]
fn reject_nonuniform_recursive_parameter() {
    adverse(
        "field-parameter",
        variant(true, &[(3, 6), (41, 6)]),
        "nonuniform parameter",
        "inductive eliminator or rule",
    );
}

#[test]
fn reject_recursion_in_result_index() {
    let nested = variant(false, &[(9, 10)]);
    adverse(
        "result-index",
        nested.clone(),
        "recursive occurrence in index",
        "recursive family in index",
    );
    let hidden = nested.replace("\"isRec\":true", "\"isRec\":false");
    assert_eq!(
        validate(hidden.as_bytes()).unwrap_err(),
        Invalid("recursive occurrence in index")
    );
    if let Some(dir) = std::env::var_os("LEANFISH_INDEXED_CASES") {
        let frozen = std::fs::read(PathBuf::from(dir).join("053")).unwrap();
        assert_eq!(
            validate(frozen.as_slice()).unwrap_err(),
            Invalid("recursive occurrence in index")
        );
    }
}

#[test]
fn reject_recursion_in_field_index() {
    adverse(
        "field-index",
        variant(true, &[(5, 7)]),
        "recursive occurrence in index",
        "recursive family in index",
    );
}

#[test]
fn traverse_both_edges_of_index_binders() {
    for kind in ["lam", "forallE"] {
        for (domain, body) in [(0, 7), (7, 0)] {
            let input = edit(&variant(false, &[(9, 10)]), |records| {
                *expr(records, 10) = json!({"ie":10,kind:{"type":domain,"body":body,"name":0,"binderInfo":"default"}});
            });
            assert_eq!(
                validate(input.as_bytes()).unwrap_err(),
                Invalid("recursive occurrence in index")
            );
        }
    }
}

#[test]
fn validate_indexed_application_shape_and_scope() {
    adverse(
        "dependent-index",
        change(CARRY, 19, "/app/arg", json!(17)),
        "index type",
        "product type mismatch",
    );
    for (input, reason) in [
        (change(SHIFT, 3, "/const/us", json!([0])), "family universe"),
        (change(SHIFT, 11, "/forallE/body", json!(6)), "family head"),
        (change(SHIFT, 11, "/forallE/body", json!(9)), "family arity"),
        (variant(false, &[(10, 4)]), "family arity"),
        (change(SHIFT, 6, "/bvar", json!(3)), "unbound variable"),
        (change(SHIFT, 10, "/app/arg", json!(6)), "index type"),
        (change(SHIFT, 7, "/app/arg", json!(0)), "index type"),
        (change(CARRY, 20, "/app/arg", json!(13)), "index type"),
        (change(CARRY, 15, "/app/arg", json!(7)), "index type"),
        (
            change(CARRY, 25, "/forallE/type", json!(2)),
            "constructor parameter type",
        ),
    ] {
        assert_eq!(validate(input.as_bytes()).unwrap_err(), Invalid(reason));
    }
    let forward = change(SHIFT, 7, "/app/arg", json!(8));
    assert!(matches!(validate(forward.as_bytes()), Err(Malformed(_))));
}

#[test]
fn decline_unresolved_indexed_prerequisites() {
    const LIMIT: usize = 1 << 20;
    let split_utf8 = " ".repeat(LIMIT - CARRY.find('α').unwrap()) + CARRY;
    assert_eq!(
        validate(split_utf8.as_bytes()).unwrap_err(),
        Unsupported("probe size")
    );
    assert_eq!(validate(&[0xff][..]).unwrap_err(), Malformed("stdin"));
    for input in [
        variant(true, &[(25, 7)]),
        change(SHIFT, 7, "/app/arg", json!(1)),
        change(SHIFT, 11, "/forallE/type", json!(1)),
        change(SHIFT, 3, "/const/name", json!(7)),
        SHIFT.replace("\"numNested\":0", "\"numNested\":1"),
        SHIFT.replace("\"numFields\":3", "\"numFields\":9"),
        SHIFT.replace("\"all\":[1]", "\"all\":[1,7]"),
        SHIFT.repeat(512),
    ] {
        assert!(matches!(validate(input.as_bytes()), Err(Unsupported(_))));
    }
}

#[test]
fn indexed_validation_is_name_independent() {
    let renamed = SHIFT.replace("Shift", "Link").replace("step", "move");
    assert_eq!(validate(renamed.as_bytes()).unwrap()[0].result.indices, [1]);
    let varied = change(&renamed, 10, "/app/arg", json!(8));
    assert_eq!(validate(varied.as_bytes()).unwrap()[0].result.indices, [0]);
}

#[test]
fn indexed_release_authorization_boundary() {
    for input in [SHIFT, CARRY] {
        validate(input.as_bytes()).unwrap();
        leanfish::check_export(input.as_bytes()).unwrap();
    }
    let hidden = SHIFT.replace("\"isRec\":true", "\"isRec\":false");
    validate(hidden.as_bytes()).unwrap();
    assert_eq!(
        leanfish::check_export(hidden.as_bytes()),
        Err(Unsupported("inconsistent recursion flag"))
    );
    save_case("recursion-flag", hidden);
}
