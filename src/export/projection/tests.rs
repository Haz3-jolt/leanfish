use super::*;
use crate::context::BinderType::{Sort, Var};
use crate::export::{Decoder, Projection};
use crate::level::{Level, Scope};
use serde_json::Value;
use std::io::Cursor;

mod lean;

fn variables(arena: &mut Arena) -> [ExprId; 5] {
    std::array::from_fn(|index| arena.push(index as u32, Expr::BVar(index)).unwrap())
}

fn decode(records: &[Value]) -> (Arena, Decoder<Cursor<Vec<u8>>>) {
    let mut stream = Vec::new();
    for record in records {
        if ["inductive", "def", "thm"]
            .iter()
            .any(|key| record.get(key).is_some())
        {
            continue;
        }
        if record.get("proj").is_some() || record.get("const").is_some() {
            serde_json::to_writer(
                &mut stream,
                &serde_json::json!({"ie":record["ie"],"sort":0}),
            )
            .unwrap();
        } else {
            serde_json::to_writer(&mut stream, record).unwrap();
        }
        stream.push(b'\n');
    }
    let mut arena = Arena::default();
    let mut decoder = Decoder::new(Cursor::new(stream));
    let declarations = crate::Declarations::new();
    while decoder
        .next_record(&mut arena, &declarations)
        .unwrap()
        .is_some()
    {}
    (arena, decoder)
}

#[test]
fn exported_field_types_match_both_accessors() {
    let export = include_str!("../../../tests/fixtures/prod-snd.ndjson");
    for input in [export.to_owned(), export.replace("Prod", "RenamedPair")] {
        let records: Vec<Value> = input
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let (arena, decoder) = decode(&records);
        let id = |index| arena.resolve(index).unwrap();
        let pi = |index| match arena.get(id(index)) {
            Expr::Pi { domain, body } => (*domain, *body),
            _ => panic!(),
        };
        let constant = &records.iter().find(|row| row["ie"] == 6).unwrap()["const"];
        let head = decoder
            .name(serde_json::from_value(constant["name"].clone()).unwrap())
            .unwrap();
        let levels: [u32; 2] = serde_json::from_value(constant["us"].clone()).unwrap();
        let levels = levels.map(|level| arena.levels.resolve(level).unwrap());
        let mut scope = Scope::new(
            &arena.levels,
            &[decoder.name(2).unwrap(), decoder.name(3).unwrap()],
        )
        .unwrap();
        let mut sort = |domain| match *arena.get(domain) {
            Expr::Sort(level) => scope.sort(level).unwrap(),
            _ => panic!(),
        };
        let descriptor = DataStructure {
            name: decoder.name(1).unwrap(),
            constructor: decoder.name(6).unwrap(),
            levels: &levels,
            parameter_sorts: &[sort(pi(4).0), sort(pi(3).0)],
            fields: &[pi(12).0, pi(11).0],
        };
        let projections: Vec<Projection> = records
            .iter()
            .filter_map(|record| record.get("proj"))
            .map(|value| serde_json::from_value(value.clone()).unwrap())
            .collect();
        assert_eq!(projections.len(), 2);
        for (payload, accessor) in projections.into_iter().zip([43, 50]) {
            let projection = decoder.projection(&arena, payload).unwrap();
            let (domain, result) = pi(accessor);
            let app = |expr| match *arena.get(expr) {
                Expr::App { function, argument } => (function, argument),
                _ => panic!(),
            };
            let (partial, beta) = app(domain);
            let (constant, alpha) = app(partial);
            assert_eq!(constant, id(6));
            let Expr::BVar(expected) = *arena.get(result) else {
                panic!()
            };
            let args = [alpha, beta].map(|arg| match arena.get(arg) {
                Expr::BVar(1) => id(9),
                Expr::BVar(0) => id(5),
                _ => panic!(),
            });
            let receiver = |expr| {
                assert_eq!(arena.get(expr), &Expr::BVar(0));
                Ok(Receiver {
                    ty: Application {
                        head,
                        levels: &levels,
                        args: &args,
                    },
                    constructor: None,
                })
            };
            let infer = |arg| {
                Ok(vec![Sort(match arena.get(arg) {
                    Expr::BVar(2) => sort(pi(14).0),
                    Expr::BVar(1) => sort(pi(13).0),
                    _ => panic!(),
                })])
            };
            assert_eq!(
                project(&arena, Some(&descriptor), projection, receiver, infer),
                Ok((vec![Var(expected)], None))
            );
            assert!(matches!(
                project(&arena, None, projection, receiver, |_| unreachable!()),
                Err(Unsupported(_))
            ));
            let opaque = |_| Err(Unsupported("opaque receiver type"));
            assert_eq!(
                project(
                    &arena,
                    Some(&descriptor),
                    projection,
                    opaque,
                    |_| unreachable!()
                ),
                Err(Unsupported("opaque receiver type"))
            );
        }
    }
}

#[test]
fn constructor_reduction_checks_the_entire_instance() {
    let mut arena = Arena::default();
    let [second, first, beta, alpha, other] = variables(&mut arena);
    let levels = [
        LevelId::ZERO,
        arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap(),
    ];
    let descriptor = DataStructure {
        name: NameId(20),
        constructor: NameId(21),
        levels: &levels,
        parameter_sorts: &[1, 2],
        fields: &[first, first],
    };
    let ty = Application {
        head: descriptor.name,
        levels: &levels,
        args: &[alpha, beta],
    };
    let constructor = Application {
        head: descriptor.constructor,
        levels: &levels,
        args: &[alpha, beta, first, second],
    };
    let check = |owner, index, ty, constructor| {
        project(
            &arena,
            Some(&descriptor),
            (owner, index, other),
            |_| Ok(Receiver { ty, constructor }),
            |arg| {
                Ok(vec![match *arena.get(arg) {
                    Expr::BVar(3) => Sort(1),
                    Expr::BVar(2) => Sort(2),
                    Expr::BVar(1) => Var(3),
                    Expr::BVar(0) => Var(2),
                    _ => return Err(Unsupported("opaque argument")),
                }])
            },
        )
    };
    let owner = descriptor.name;
    assert_eq!(check(owner, 0, ty, None), Ok((vec![Var(3)], None)));
    assert_eq!(
        check(owner, 0, ty, Some(constructor)),
        Ok((vec![Var(3)], Some(first)))
    );
    assert_eq!(
        check(owner, 1, ty, Some(constructor)),
        Ok((vec![Var(2)], Some(second)))
    );
    for index in [2, usize::MAX] {
        assert!(matches!(
            check(owner, index, ty, Some(constructor)),
            Err(Invalid(_))
        ));
    }
    assert!(matches!(
        check(NameId(22), 0, ty, Some(constructor)),
        Err(Invalid(_))
    ));
    let swapped = [levels[1], levels[0]];
    let wrong_params = [beta, alpha];
    for (head, levels, args) in [
        (NameId(22), ty.levels, ty.args),
        (owner, &swapped, ty.args),
        (owner, &levels[..1], ty.args),
        (owner, &levels, &wrong_params),
        (owner, &levels, &ty.args[..1]),
    ] {
        let wrong = Application { head, levels, args };
        assert!(check(owner, 0, wrong, None).is_err());
    }
    let mismatched = [beta, alpha, first, second];
    let wrong_field = [alpha, beta, first, first];
    let extra = [alpha, beta, first, second, other];
    let ctor = descriptor.constructor;
    for (head, levels, args) in [
        (NameId(22), constructor.levels, constructor.args),
        (ctor, &swapped, constructor.args),
        (ctor, &levels, &mismatched),
        (ctor, &levels, &wrong_field),
        (ctor, &levels, &extra),
        (ctor, &levels, &constructor.args[..3]),
    ] {
        let wrong = Application { head, levels, args };
        assert!(check(owner, 0, ty, Some(wrong)).is_err());
    }
}

#[test]
fn function_field_lifts_parameters_and_declines_dependencies() {
    let mut arena = Arena::default();
    let [bound, beta, alpha, gamma, free] = variables(&mut arena);
    let tail = arena
        .push(
            5,
            Expr::Pi {
                domain: alpha,
                body: alpha,
            },
        )
        .unwrap();
    let binary = arena
        .push(
            6,
            Expr::Pi {
                domain: alpha,
                body: tail,
            },
        )
        .unwrap();
    let dependent = arena
        .push(
            7,
            Expr::Pi {
                domain: alpha,
                body: bound,
            },
        )
        .unwrap();
    let ty = Application {
        head: NameId(8),
        levels: &[],
        args: &[alpha, beta, gamma],
    };
    let check = |fields: &[ExprId], index| {
        let descriptor = DataStructure {
            name: ty.head,
            constructor: NameId(9),
            levels: &[],
            parameter_sorts: &[1; 3],
            fields,
        };
        project(
            &arena,
            Some(&descriptor),
            (ty.head, index, bound),
            |_| {
                Ok(Receiver {
                    ty,
                    constructor: None,
                })
            },
            |_| Ok(vec![Sort(1)]),
        )
    };
    assert_eq!(
        check(&[binary], 0),
        Ok((vec![Var(5), Var(2), Var(2)], None))
    );
    for field in [bound, dependent, free] {
        assert!(matches!(check(&[alpha, field], 1), Err(Unsupported(_))));
    }
    let opaque = arena
        .push(
            8,
            Expr::App {
                function: alpha,
                argument: bound,
            },
        )
        .unwrap();
    assert!(matches!(
        field_type(&arena, opaque, 1, &[2, 1, 3]),
        Err(Unsupported(_))
    ));
}
