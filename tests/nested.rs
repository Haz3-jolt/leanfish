#[path = "../examples/nested/main.rs"]
pub mod nested;

use leanfish::CheckError::{Invalid, Malformed, Unsupported};
use nested::validate;
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

const EXPORT: &str = include_str!("fixtures/nested.ndjson");

fn variant(change: impl FnOnce(&mut Vec<Value>)) -> String {
    let mut records: Vec<Value> = EXPORT
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    records.sort_by_key(|record| record.get("inductive").is_some());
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

fn group(records: &mut [Value], index: usize) -> &mut Value {
    records
        .iter_mut()
        .filter_map(|record| record.get_mut("inductive"))
        .nth(index)
        .unwrap()
}

fn pi(domain: usize, body: usize) -> Value {
    json!({"forallE":{"name":3,"binderInfo":"default","type":domain,"body":body}})
}

fn insert(records: &mut Vec<Value>, mut node: Value) -> usize {
    let id = records
        .iter()
        .filter(|record| record.get("ie").is_some())
        .count();
    node["ie"] = json!(id);
    records.insert(records.len() - 2, node);
    id
}

fn constructor(records: &mut Vec<Value>, first: usize, second: usize) {
    let tail = insert(records, pi(second, 65));
    let fields = insert(records, pi(first, tail));
    let inner = insert(records, pi(56, fields));
    let ty = insert(records, pi(56, inner));
    group(records, 1)["ctors"][0]["type"] = json!(ty);
}

#[test]
fn positive_uniform_container() {
    let renamed = EXPORT.replace("Chain", "Spine").replace("Tree", "Grove");
    for input in [EXPORT, &renamed] {
        let evidence = validate(input.as_bytes()).unwrap();
        assert_eq!(
            (evidence.container, evidence.position, evidence.family),
            (1, 0, 22)
        );
        assert_eq!(
            (evidence.constructor, evidence.depth, evidence.application),
            (24, 3, 62)
        );
        assert_eq!(evidence.levels, [0]);
        assert!(evidence.family_levels.is_empty());
        assert_eq!(evidence.parameters, 2);
        assert_eq!(
            evidence.arguments,
            [nested::recursive::syntax::field::Field::Recursive]
        );
    }
}

#[test]
fn nonuniform_container_parameter() {
    let input = variant(|records| {
        let field = insert(records, json!({"app":{"fn":2,"arg":7}}));
        let tail = insert(records, pi(field, 9));
        let fields = insert(records, pi(3, tail));
        let ty = insert(records, pi(0, fields));
        group(records, 0)["ctors"][1]["type"] = json!(ty);
    });
    assert_eq!(
        validate(input.as_bytes()),
        Err(Invalid("nonuniform container parameter"))
    );
}

#[test]
fn uniform_family_arguments() {
    for (first, second, nested) in [(8, 6, 61), (6, 8, 62), (8, 8, 62), (8, 3, 62)] {
        let input = variant(|records| {
            expr(records, 61)["app"]["arg"] = json!(first);
            expr(records, 62)["app"]["arg"] = json!(second);
            expr(records, 63)["app"]["arg"] = json!(nested);
        });
        assert_eq!(
            validate(input.as_bytes()),
            Err(Invalid("nonuniform family parameter"))
        );
    }
    let first_field = variant(|records| {
        let nested = insert(records, json!({"app":{"fn":59,"arg":71}}));
        constructor(records, nested, 8);
    });
    assert_eq!(validate(first_field.as_bytes()).unwrap().depth, 2);
}

#[test]
fn negative_container_position() {
    let input = variant(|records| {
        let arrow = insert(records, pi(3, 6));
        let fields = insert(records, pi(arrow, 10));
        let ty = insert(records, pi(0, fields));
        group(records, 0)["ctors"][1]["type"] = json!(ty);
    });
    assert_eq!(
        validate(input.as_bytes()),
        Err(Invalid("negative container position"))
    );
    for domain in [62, 63] {
        let input = variant(|records| {
            let arrow = insert(records, pi(domain, 65));
            constructor(records, 6, arrow);
        });
        assert_eq!(
            validate(input.as_bytes()),
            Err(Invalid("negative recursive occurrence"))
        );
    }
}

#[test]
fn proposition_container() {
    let input = variant(|records| {
        let prop = insert(records, json!({"sort":0}));
        let ty = insert(records, pi(0, prop));
        group(records, 0)["types"][0]["type"] = json!(ty);
    });
    assert_eq!(
        validate(input.as_bytes()),
        Err(Invalid("proposition container"))
    );
}

#[test]
fn container_universes() {
    let higher = variant(|records| expr(records, 59)["const"]["us"] = json!([4]));
    let lift = variant(|records| {
        expr(records, 0)["sort"] = json!(0);
        let result = insert(records, json!({"sort":2}));
        let ty = insert(records, pi(0, result));
        group(records, 0)["types"][0]["type"] = json!(ty);
        let prop = insert(records, json!({"sort":0}));
        let rest = insert(records, pi(56, prop));
        let ty = insert(records, pi(56, rest));
        group(records, 1)["types"][0]["type"] = json!(ty);
    });
    for input in [higher, lift] {
        assert_eq!(
            validate(input.as_bytes()),
            Err(Invalid("container universe"))
        );
    }
    assert!(validate(EXPORT.as_bytes()).is_ok());
}

#[test]
fn unresolved_prerequisites() {
    let intervening = variant(|records| {
        let family = records.pop().unwrap();
        records.push(json!({"in":30,"str":{"pre":0,"str":"ChainAlias"}}));
        records.push(json!({"def":{
            "all":[30],"name":30,"levelParams":[2],"type":1,"value":2,
            "safety":"safe","hints":"abbrev"
        }}));
        records.push(family);
    });
    let (prefix, _) = intervening.rsplit_once(r#"{"inductive""#).unwrap();
    leanfish::check_export(prefix.as_bytes()).unwrap();
    for input in [
        intervening.as_str(),
        include_str!("fixtures/identity.ndjson"),
    ] {
        assert_eq!(validate(input.as_bytes()), Err(Unsupported("declaration")));
    }
    let incomplete = variant(|records| *expr(records, 0) = json!({"ie":0}));
    assert_eq!(
        validate(incomplete.as_bytes()),
        Err(Malformed("unexpected fields"))
    );
    for input in [
        variant(|records| records.retain(|record| record["inductive"]["types"][0]["name"] != 1)),
        variant(|records| expr(records, 59)["const"]["us"] = json!([3])),
        variant(|records| expr(records, 60)["const"]["us"] = json!([0])),
        variant(|records| group(records, 0)["recs"] = json!([])),
        variant(|records| expr(records, 59)["const"]["name"] = json!(4)),
        variant(|records| expr(records, 67)["forallE"]["type"] = json!(56)),
        variant(|records| group(records, 1)["types"][0]["numIndices"] = json!(1)),
    ] {
        assert!(matches!(validate(input.as_bytes()), Err(Unsupported(_))));
    }
    let forged = variant(|records| group(records, 0)["recs"][0]["rules"][0]["rhs"] = json!(3));
    assert!(validate(forged.as_bytes()).is_err());
    let wrong_result = variant(|records| expr(records, 65)["app"]["arg"] = json!(3));
    assert_eq!(
        validate(wrong_result.as_bytes()),
        Err(Unsupported("constructor result"))
    );
}

#[test]
fn probe_size_precedes_utf8_decoding() {
    const LIMIT: usize = 1 << 20;
    let oversized = " ".repeat(LIMIT - EXPORT.find('α').unwrap()) + EXPORT;
    assert_eq!(
        validate(oversized.as_bytes()),
        Err(Unsupported("probe size"))
    );
    assert_eq!(validate(&b"\xce"[..]), Err(Malformed("stdin")));
}

#[test]
fn classification_never_authorizes_acceptance() {
    assert!(validate(EXPORT.as_bytes()).is_ok());
    assert_eq!(
        leanfish::check_export(EXPORT.as_bytes()),
        Err(Unsupported("nested inductive recursors"))
    );
    let binary = std::env::var_os("LEANFISH_TEST_BIN")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_leanfish").into());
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
        .write_all(EXPORT.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(output.stderr, b"unsupported: nested inductive recursors\n");
}
