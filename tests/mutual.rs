#[path = "mutual/input.rs"]
mod input;
#[path = "../src/kernel/mutual.rs"]
mod mutual;

use input::{Fixture, Node, decode};
use leanfish::CheckError::{self, Invalid, Malformed, Unsupported};
use mutual::Domain;
use std::io::Write;
use std::process::{Command, Stdio};

type Result<T> = std::result::Result<T, CheckError>;
const EXPORT: &str = include_str!("fixtures/mutual.ndjson");

fn direct() -> Fixture {
    decode(EXPORT, 0).unwrap()
}

fn indexed() -> Fixture {
    decode(EXPORT, 1).unwrap()
}

fn wrong_owner(stream: &str) -> String {
    stream.replace(
        r#""body":1,"name":7,"type":2"#,
        r#""body":2,"name":7,"type":2"#,
    )
}

fn renamed() -> String {
    EXPORT
        .replace("Twig", "First")
        .replace("Bud", "Second")
        .replace("PathA", "Other")
        .replace("PathB", "Another")
        .replace("lean4export", "irrelevant")
        .replace("4b0b4e96", "12345678")
}

#[test]
fn mutual_siblings_validate_simultaneously() {
    for stream in [EXPORT, &renamed()] {
        let batch = decode(stream, 0).unwrap().validate().unwrap();
        let [first, second] = batch.members() else {
            panic!()
        };
        assert_eq!((first.name, second.name), (1, 2));
        assert_eq!(first.sort, second.sort);
        assert_eq!(first.sort.offset, 1);
        assert!(
            matches!(&first.constructors[0].fields[..], [Domain::Direct(app)] if app.target == second.name)
        );
        assert!(
            matches!(&second.constructors[1].fields[..], [Domain::Direct(app)] if app.target == first.name)
        );
        let batch = decode(stream, 1).unwrap().validate().unwrap();
        assert_eq!(batch.universes(), [9, 20]);
        assert_eq!(batch.parameters().len(), 3);
        assert_eq!(batch.members()[0].indices, [Domain::Local(0)]);
        let step = &batch.members()[0].constructors[0];
        assert_eq!(step.result.arguments, [0, 1, 2, 3]);
        assert!(matches!(&step.fields[2], Domain::Direct(app) if app.arguments == [0, 1, 2, 4]));
    }
}

#[test]
fn mutual_parameter_agreement() {
    for constructor in [false, true] {
        for mutation in 0..3 {
            let mut fixture = indexed();
            let member = &mut fixture.members[1];
            let decl = if constructor {
                &mut member.constructors[1]
            } else {
                &mut member.decl
            };
            let root = decl.ty;
            let Node::Pi(_, rest) = fixture.nodes[root] else {
                panic!()
            };
            let Node::Pi(_, tail) = fixture.nodes[rest] else {
                panic!()
            };
            match mutation {
                0 => decl.params -= 1,
                1 => fixture.nodes.push(Node::Pi(76, rest)),
                _ => {
                    fixture.nodes.push(Node::Pi(75, tail));
                    fixture.nodes.push(Node::Pi(76, fixture.nodes.len() - 1));
                }
            }
            if mutation != 0 {
                decl.ty = fixture.nodes.len() - 1;
            }
            assert!(matches!(fixture.validate(), Err(Invalid(_))));
        }
    }
}

#[test]
fn mutual_universe_agreement() {
    for mutation in 0..6 {
        let mut fixture = indexed();
        match mutation {
            0 => fixture.members[1].decl.universes.reverse(),
            1 => fixture.members[1].constructors[0].universes.reverse(),
            2 => fixture.nodes[76] = Node::Sort(6),
            3 => fixture.nodes[81] = Node::Const(29, vec![3, 2]),
            4 => fixture.nodes[86] = Node::Const(19, vec![2]),
            _ => {
                let mut root = 76;
                for domain in [39, 8, 76, 75] {
                    fixture.nodes.push(Node::Pi(domain, root));
                    root = fixture.nodes.len() - 1;
                }
                fixture.members[1].decl.ty = root;
            }
        }
        assert!(
            matches!(fixture.validate(), Err(Invalid(_))),
            "mutation {mutation}"
        );
    }
}

#[test]
fn mutual_constructor_results() {
    assert!(matches!(
        decode(&wrong_owner(EXPORT), 0).unwrap().validate(),
        Err(Invalid("constructor result owner"))
    ));
    for (id, expression) in [
        (89, Node::App(88, 39)),
        (90, Node::App(89, 9)),
        (90, Node::App(88, 11)),
        (85, Node::App(84, 19)),
        (26, Node::Var(6)),
    ] {
        let mut fixture = indexed();
        fixture.nodes[id] = expression;
        assert!(
            matches!(fixture.validate(), Err(Invalid(_))),
            "expression {id}"
        );
    }
}

#[test]
fn mutual_scope_is_phase_local() {
    let mut fixture = direct();
    fixture.nodes.push(Node::Pi(2, 0));
    fixture.members[1].decl.ty = fixture.nodes.len() - 1;
    fixture.members[1].decl.extra = 1;
    assert!(matches!(
        fixture.validate(),
        Err(Invalid("family in header"))
    ));
    for name in [4, 8, 7] {
        let mut fixture = direct();
        let grow = &mut fixture.members[0].constructors[0];
        let Node::Pi(_, result) = fixture.nodes[grow.ty] else {
            panic!()
        };
        let domain = fixture.nodes.len();
        fixture.nodes.push(Node::Const(name, vec![]));
        grow.ty = fixture.nodes.len();
        fixture.nodes.push(Node::Pi(domain, result));
        assert!(
            matches!(
                fixture.validate(),
                Err(Unsupported("not a staged family type"))
            ),
            "field reference {name}"
        );
    }
}

#[test]
fn mutual_publication_is_atomic() {
    let batch = direct().validate().unwrap();
    assert_eq!(
        batch
            .members()
            .iter()
            .map(|member| member.constructors.len())
            .collect::<Vec<_>>(),
        [1, 2]
    );
    assert_eq!(batch.members()[1].constructors[1].name, 5);
    assert_eq!(batch.members()[1].constructors[1].result.target, 2);
    assert!(matches!(
        decode(&wrong_owner(EXPORT), 0).unwrap().validate(),
        Err(Invalid("constructor result owner"))
    ));
    for occupied in [1, 5, 18] {
        assert!(matches!(
            direct().check(|id| id == occupied),
            Err(Invalid("declaration collision"))
        ));
    }
    assert!(matches!(
        leanfish::check_export(EXPORT.as_bytes()),
        Err(Unsupported(_))
    ));
}

#[test]
fn mutual_unresolved_gates_decline() {
    let nested = EXPORT.replacen(r#""numNested":0"#, r#""numNested":1"#, 1);
    assert!(matches!(decode(&nested, 0), Err(Unsupported(_))));
    let mut fixture = direct();
    fixture.nodes.push(Node::Pi(4, 2));
    fixture.members[0].constructors[0].ty = fixture.nodes.len() - 1;
    assert!(matches!(fixture.validate(), Err(Unsupported(_))));
    let mut fixture = indexed();
    fixture.nodes[84] = Node::App(83, 9);
    assert!(matches!(
        fixture.validate(),
        Err(Unsupported("nonuniform or nested mutual field"))
    ));
}

#[test]
fn mutual_acceptance_boundary() {
    for stream in [EXPORT, &renamed()] {
        for input in [stream, &wrong_owner(stream)] {
            let binary = std::env::var_os("LEANFISH_TEST_BIN")
                .unwrap_or_else(|| env!("CARGO_BIN_EXE_leanfish").into());
            let mut child = Command::new(binary)
                .env_clear()
                .env("PATH", "")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            if let Err(error) = child.stdin.take().unwrap().write_all(input.as_bytes()) {
                assert_eq!(error.kind(), std::io::ErrorKind::BrokenPipe);
            }
            let output = child.wait_with_output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert!(output.stderr.starts_with(b"unsupported:"));
        }
    }
}
