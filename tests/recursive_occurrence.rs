#[path = "../examples/recursive/main.rs"]
mod recursive;

use leanfish::CheckError::{Invalid, Unsupported};
use recursive::occurrence::{Failure, FamilyShape, Occurrence, classify_occurrence};
use recursive::syntax::{
    Node::{self, *},
    Term,
};
use serde_json::{Value, json};

const BRANCH: &str = include_str!("fixtures/Branch.ndjson");
const GROVE: &str = include_str!("fixtures/Grove.ndjson");
const SPROUT: &str = include_str!("fixtures/Sprout.ndjson");

fn shape() -> FamilyShape<'static> {
    FamilyShape {
        owner: 1,
        levels: &[1],
        parameters: &[None],
        indices: 0,
    }
}

fn classify(nodes: &[Node]) -> Result<Option<Occurrence>, Failure> {
    classify_occurrence(nodes, nodes.len() - 1, shape(), 0, 64)
}

fn family() -> Node {
    Const(1, vec![1])
}

#[test]
fn positive_function_occurrences() {
    for count in 0..=5 {
        let mut nodes = vec![family(), Var(count), App(0, 1)];
        let mut root = 2;
        for depth in (0..count).rev() {
            nodes.push(Var(depth));
            nodes.push(Pi(nodes.len() - 1, root));
            root = nodes.len() - 1;
        }
        if count == 5 {
            assert_eq!(
                classify(&nodes),
                Err(Failure::Unsupported("function telescope"))
            );
        } else {
            let witness = classify(&nodes).unwrap().unwrap();
            let domains = witness.domains();
            assert_eq!(domains.len(), count);
            assert!(domains.iter().all(|term| matches!(term, Term::Var(0))));
        }
    }
}

#[test]
fn nonrecursive_function_field() {
    assert_eq!(classify(&[Var(0), Var(1), Pi(0, 1)]), Ok(None));
    let dependent = FamilyShape {
        parameters: &[None, Some(0)],
        ..shape()
    };
    let nodes = [Var(1), Var(0), App(0, 1), Pi(0, 2)];
    assert_eq!(classify_occurrence(&nodes, 3, dependent, 0, 64), Ok(None));
}

#[test]
fn reject_recursive_domains() {
    for nodes in [
        vec![family(), Var(0), App(0, 1), Var(1), Pi(2, 3)],
        vec![family(), Var(0), Var(1), App(0, 2), Pi(3, 2), Pi(1, 4)],
        vec![family(), Var(0), App(0, 1), Var(1), Pi(2, 3), Pi(4, 3)],
        vec![family(), Var(0), App(0, 1), App(1, 2), Pi(3, 1)],
    ] {
        assert_eq!(classify(&nodes), Err(Failure::Negative));
    }
    let negative = BRANCH
        .replace(
            r#""body":7,"name":11,"type":3"#,
            r#""body":6,"name":11,"type":4"#,
        )
        .replace("\"isRec\":true", "\"isRec\":false")
        .replace("\"numMotives\":1", "\"numMotives\":0");
    assert_eq!(
        recursive::validate(negative.as_bytes()),
        Err(Invalid("negative recursive occurrence"))
    );
}

#[test]
fn recursive_index_occurrences() {
    let indexed = FamilyShape {
        indices: 1,
        ..shape()
    };
    let nodes = [
        family(),
        Var(0),
        Var(1),
        App(0, 2),
        App(3, 1),
        Pi(1, 4),
        App(3, 4),
        Pi(1, 6),
    ];
    let witness = classify_occurrence(&nodes, 5, indexed, 0, 64)
        .unwrap()
        .unwrap();
    let expected = [
        Var(3),
        Var(0),
        Var(1),
        App(0, 1),
        App(2, 1),
        App(3, 4),
        Pi(0, 5),
    ];
    let ih = witness.induction_hypothesis(1, 3, 4).unwrap();
    assert!(ih.matches(&expected, 6, 4));
    assert_eq!(
        classify_occurrence(&nodes, 7, indexed, 0, 64),
        Err(Failure::RecursiveIndex)
    );
    let predicate = FamilyShape {
        parameters: &[],
        ..indexed
    };
    let nested = [family(), Var(0), App(0, 1), App(0, 2)];
    assert!(
        classify_occurrence(&nested, 2, predicate, 1, 64)
            .unwrap()
            .is_some()
    );
    assert_eq!(
        classify_occurrence(&nested, 3, predicate, 1, 64),
        Err(Failure::RecursiveIndex)
    );
}

#[test]
fn uniform_parameters_under_binders() {
    let two = FamilyShape {
        parameters: &[None, None],
        ..shape()
    };
    let mut nodes = [family(), Var(1), Var(2), App(0, 2), App(3, 1), Pi(1, 4)];
    assert!(
        classify_occurrence(&nodes, 5, two, 0, 64)
            .unwrap()
            .is_some()
    );
    for (first, second) in [(1, 2), (2, 0), (0, 1), (1, 1)] {
        nodes[2] = Var(first);
        nodes[1] = Var(second);
        assert!(classify_occurrence(&nodes, 5, two, 0, 64).is_err());
    }
    for nodes in [
        vec![Const(2, vec![1]), Var(0), App(0, 1)],
        vec![Const(1, vec![2]), Var(0), App(0, 1)],
        vec![family()],
        vec![family(), Var(0), App(0, 1), App(2, 1)],
    ] {
        assert!(!matches!(classify(&nodes), Ok(Some(_))));
    }
}

#[test]
fn dependent_ih_preserves_scope() {
    let mut tables = recursive::input::Tables::default();
    let group = SPROUT
        .lines()
        .skip(1)
        .find_map(|line| {
            let record: Value = serde_json::from_str(line).unwrap();
            if let Some(group) = record.get("inductive") {
                return Some(group.clone());
            }
            tables.push(&record).unwrap();
            None
        })
        .unwrap();
    let fifth_domain = |mut root: usize| {
        for _ in 0..4 {
            let Pi(_, body) = tables.nodes[root] else {
                panic!()
            };
            root = body;
        }
        let Pi(domain, _) = tables.nodes[root] else {
            panic!()
        };
        domain
    };
    let field = fifth_domain(tables.expr(&group["ctors"][1]["type"]).unwrap());
    let minor = fifth_domain(tables.expr(&group["recs"][0]["type"]).unwrap());
    let indexed = FamilyShape {
        parameters: &[None, Some(0)],
        indices: 1,
        ..shape()
    };
    let witness = classify_occurrence(&tables.nodes, field, indexed, 2, 64)
        .unwrap()
        .unwrap();
    let expected = [
        Var(7),
        Var(0),
        Var(1),
        Var(3),
        App(0, 1),
        App(0, 2),
        App(3, 2),
        App(6, 1),
        App(5, 7),
        Pi(4, 8),
        Pi(0, 9),
    ];
    let ih = witness.induction_hypothesis(2, 6, 8).unwrap();
    assert!(ih.matches(&expected, 10, 8));
    assert!(ih.matches(&tables.nodes, fifth_domain(minor), 8));
    assert!(witness.induction_hypothesis(2, 6, 6).is_none());
    assert!(witness.induction_hypothesis(2, 6, usize::MAX).is_none());
    let mut negative = tables.nodes;
    let Pi(_, second) = negative[field] else {
        panic!()
    };
    let Pi(_, result) = negative[second] else {
        panic!()
    };
    let Pi(first, _) = negative[field] else {
        panic!()
    };
    negative.push(Pi(second, result));
    negative.push(Pi(first, negative.len() - 1));
    assert_eq!(
        classify_occurrence(&negative, negative.len() - 1, indexed, 2, 64),
        Err(Failure::Negative)
    );
    assert!(matches!(
        recursive::validate(SPROUT.as_bytes()),
        Err(Unsupported(_))
    ));
}

fn change_arguments(export: &str, mutations: &[(usize, usize)]) -> String {
    let mut changed = String::new();
    for line in export.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        for &(id, arg) in mutations {
            if record["ie"] == id {
                assert_ne!(record["app"]["arg"], arg);
                record["app"]["arg"] = json!(arg);
            }
        }
        changed.push_str(&record.to_string());
        changed.push('\n');
    }
    changed
}

#[test]
fn mixed_branch_requires_pointwise_rule() {
    assert_eq!(recursive::validate(GROVE.as_bytes()), Ok((1, 0)));
    let swapped = [(103, 3), (104, 6)];
    for mutations in [&[(76, 6)][..], &[(95, 6)], &swapped, &[(108, 95)]] {
        let changed = change_arguments(GROVE, mutations);
        assert_eq!(
            recursive::validate(changed.as_bytes()),
            Err(Invalid("computation rule"))
        );
    }
}

#[test]
fn higher_order_eliminator() {
    assert_eq!(recursive::validate(BRANCH.as_bytes()), Ok((1, 0)));
    for (id, arg, reason) in [(21, 6, "eliminator type"), (48, 3, "computation rule")] {
        let changed = change_arguments(BRANCH, &[(id, arg)]);
        assert_eq!(
            recursive::validate(changed.as_bytes()),
            Err(Invalid(reason))
        );
    }
    let fold = format!("{BRANCH}{{\"def\":{{}}}}\n");
    assert_eq!(
        recursive::validate(fold.as_bytes()),
        Err(Unsupported("higher-order fold"))
    );
}

#[test]
fn unresolved_occurrences_decline() {
    for domain in [Lam(1, 1), Sort(1), Const(2, vec![]), App(1, 1)] {
        assert!(matches!(
            classify(&[family(), Var(0), Var(1), App(0, 2), domain, Pi(4, 3)]),
            Err(Failure::Unsupported(_))
        ));
    }
    assert!(matches!(
        classify(&[family(), Const(2, vec![]), App(1, 0)]),
        Err(Failure::Unsupported(_))
    ));
    assert!(matches!(
        classify_occurrence(&[family(), Var(0), App(0, 1)], 2, shape(), 0, 1),
        Err(Failure::Unsupported(_))
    ));
    let mut dag = vec![Var(0)];
    for id in 0..10 {
        dag.push(App(id, id));
    }
    dag.push(Pi(10, 0));
    assert_eq!(
        classify(&dag),
        Err(Failure::Unsupported("occurrence bound"))
    );
    let mutual = BRANCH.replace("\"types\":[", "\"types\":[{},");
    assert_eq!(
        recursive::validate(mutual.as_bytes()),
        Err(Unsupported("mutual inductive"))
    );
}

#[test]
fn release_checks_higher_order_and_indexed_groups() {
    assert_eq!(recursive::validate(BRANCH.as_bytes()), Ok((1, 0)));
    for group in [BRANCH, GROVE, SPROUT] {
        leanfish::check_export(group.as_bytes()).unwrap();
    }
    let forged = BRANCH.replace(r#""rhs":55"#, r#""rhs":39"#);
    assert!(matches!(
        leanfish::check_export(forged.as_bytes()),
        Err(Invalid(_))
    ));
}
