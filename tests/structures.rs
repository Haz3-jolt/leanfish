use leanfish::{CheckError, check_export};
use serde_json::{Value, json};
use std::collections::HashMap;

#[path = "../src/export/structure.rs"]
mod structure;

use structure::{Group, Node, Signature};

const NBOX: &str = include_str!("fixtures/nbox.ndjson");
const MAGMA: &str = include_str!("fixtures/magma.ndjson");

#[test]
fn structure_authorization_is_disabled() {
    assert!(matches!(
        check_export(NBOX.as_bytes()),
        Err(CheckError::Unsupported(_))
    ));
    assert!(matches!(
        check_export(MAGMA.as_bytes()),
        Err(CheckError::Unsupported(_))
    ));
}

fn number(value: &Value) -> usize {
    value.as_u64().unwrap() as usize
}

fn signature(decl: &Value) -> Signature<usize, usize> {
    Signature {
        name: number(&decl["name"]),
        params: decl["levelParams"]
            .as_array()
            .unwrap()
            .iter()
            .map(number)
            .collect(),
        ty: number(&decl["type"]),
    }
}

fn group(record: &Value) -> Group<usize, usize> {
    let owner = &record["types"][0];
    let ctor = &record["ctors"][0];
    let rec = &record["recs"][0];
    Group {
        family: signature(owner),
        constructor: signature(ctor),
        recursor: signature(rec),
        rhs: number(&rec["rules"][0]["rhs"]),
        num_params: owner["numParams"].as_u64().unwrap().try_into().unwrap(),
        num_indices: owner["numIndices"].as_u64().unwrap().try_into().unwrap(),
        num_fields: ctor["numFields"].as_u64().unwrap().try_into().unwrap(),
        safe: [owner, ctor, rec]
            .iter()
            .all(|decl| decl["isUnsafe"] == false),
        recursive: owner["isRec"] != false,
        large_elim: owner["hasLargeElim"] == true,
        ordinary: owner["isImpredicative"] == false && owner["isK"] == false && rec["k"] == false,
    }
}

type Nodes = Vec<Option<Node<usize, usize>>>;

fn fixture(input: &str) -> (Nodes, Group<usize, usize>) {
    let mut nodes = Vec::new();
    let mut levels = vec![Value::Null];
    for line in input.lines() {
        let record: Value = serde_json::from_str(line).unwrap();
        if record.get("il").is_some() {
            levels.push(record);
        } else if record.get("ie").is_some() {
            assert_eq!(nodes.len(), number(&record["ie"]));
            let param = |index: &Value| number(&levels[number(index)]["param"]);
            if record["sort"] == 0 {
                nodes.push(None);
                continue;
            }
            nodes.push(Some(if let Some(sort) = record.get("sort") {
                let level = &levels[number(sort)];
                if let Some(base) = level.get("succ") {
                    Node::Type((base != 0).then(|| param(base)))
                } else {
                    Node::Sort(param(sort))
                }
            } else if let Some(constant) = record.get("const") {
                let us = constant["us"].as_array().unwrap();
                assert!(us.len() <= 1);
                Node::Const(number(&constant["name"]), us.first().map(param))
            } else if let Some(var) = record.get("bvar") {
                Node::Var(number(var))
            } else if let Some(pi) = record.get("forallE") {
                Node::Pi(number(&pi["type"]), number(&pi["body"]))
            } else if let Some(lam) = record.get("lam") {
                Node::Lam(number(&lam["type"]), number(&lam["body"]))
            } else {
                Node::App(number(&record["app"]["fn"]), number(&record["app"]["arg"]))
            }));
        }
    }
    let last: Value = serde_json::from_str(input.lines().last().unwrap()).unwrap();
    (nodes, group(&last["inductive"]))
}

#[test]
fn actual_box_and_atomic_group() {
    let (nodes, group) = fixture(NBOX);
    let checked = group.clone().check(|index| nodes[index]).unwrap();
    let mut published = HashMap::from([(
        5,
        Signature {
            name: 5,
            ty: 0,
            params: vec![],
        },
    )]);
    let before = published.clone();
    assert!(checked.publish(&mut published).is_err());
    assert_eq!(published, before);
    published.clear();
    let checked = group.check(|index| nodes[index]).unwrap();
    checked.publish(&mut published).unwrap();
    assert_eq!(
        [published[&1].ty, published[&3].ty, published[&5].ty],
        [1, 7, 22]
    );
}

#[test]
fn polymorphic_binary_field() {
    let (nodes, group) = fixture(MAGMA);
    group.clone().check(|id| nodes[id]).unwrap();
    for (index, bad) in [
        (35, Node::Type(Some(2))),
        (39, Node::Const(17, Some(2))),
        (47, Node::Const(19, Some(2))),
        (46, Node::Pi(1, 45)),
        (58, Node::Pi(11, 9)),
        (59, Node::Lam(46, 7)),
    ] {
        let mut forged = nodes.clone();
        forged[index] = Some(bad);
        assert!(
            group.clone().check(|id| forged[id]).is_err(),
            "{index}: {bad:?}"
        );
    }
    let mut captured = group.clone();
    captured.recursor.params[0] = captured.family.params[0];
    assert!(captured.check(|id| nodes[id]).is_err());
}

#[test]
fn forged_structure_members() {
    let (nodes, group) = fixture(NBOX);
    for (index, bad) in [
        (0, Node::Type(Some(6))),
        (2, Node::Var(1)),
        (3, Node::Const(1, Some(6))),
        (3, Node::Const(42, None)),
        (5, Node::App(3, 2)),
        (6, Node::Pi(8, 5)),
        (6, Node::Pi(28, 5)),
        (9, Node::Sort(1)),
        (11, Node::Const(5, None)),
        (15, Node::App(12, 14)),
        (16, Node::Pi(2, 15)),
        (18, Node::App(4, 2)),
        (23, Node::App(2, 4)),
        (24, Node::Lam(4, 23)),
        (25, Node::Lam(10, 24)),
        (27, Node::Pi(0, 26)),
    ] {
        let mut forged = nodes.clone();
        forged.push(Some(Node::Pi(8, 2)));
        forged[index] = Some(bad);
        assert!(
            group.clone().check(|id| forged[id]).is_err(),
            "{index}: {bad:?}"
        );
    }
}

#[test]
fn unsafe_and_forged_metadata() {
    let (nodes, _) = fixture(NBOX);
    let record: Value = serde_json::from_str(NBOX.lines().last().unwrap()).unwrap();
    for (path, replacement) in [
        ("/types/0/isUnsafe", json!(true)),
        ("/ctors/0/isUnsafe", json!(true)),
        ("/recs/0/isUnsafe", json!(true)),
        ("/types/0/isRec", json!(true)),
        ("/types/0/numIndices", json!(1)),
        ("/types/0/numParams", json!(2)),
        ("/ctors/0/numFields", json!(2)),
        ("/types/0/isImpredicative", json!(true)),
        ("/types/0/hasLargeElim", json!(false)),
        ("/recs/0/k", json!(true)),
        ("/recs/0/levelParams", json!([])),
        ("/recs/0/rules/0/rhs", json!(1000)),
        ("/recs/0/name", json!(3)),
    ] {
        let mut changed = record["inductive"].clone();
        *changed.pointer_mut(path).unwrap() = replacement;
        assert!(
            group(&changed)
                .check(|id| nodes.get(id).copied().flatten())
                .is_err(),
            "{path}"
        );
    }
}
