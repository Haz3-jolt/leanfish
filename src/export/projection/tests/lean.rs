use super::*;
use crate::context::lookup;
use serde_json::json;
use std::io::Write;
use std::process::{Command, Stdio};

fn index(value: &Value) -> u32 {
    value.as_u64().unwrap().try_into().unwrap()
}

fn replay(records: &[Value], lhs: u32, payload: &Value, valid: bool) {
    let mut lean = Command::new("leanchecker")
        .args(["--from-export", "/dev/stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let replacement = json!({"ie":lhs, "proj":payload});
    let mut input = lean.stdin.take().unwrap();
    for record in records {
        let row = if record["ie"] == lhs {
            &replacement
        } else {
            record
        };
        writeln!(input, "{row}").unwrap();
    }
    drop(input);
    let output = lean.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(i32::from(!valid)), "{output:?}");
    if !valid {
        let message = [output.stdout, output.stderr].concat();
        assert!(String::from_utf8_lossy(&message).contains("(kernel) invalid projection"));
    }
}

#[test]
#[ignore = "run bash scripts/check-projections.sh with pinned Lean"]
fn exported_reductions() {
    let export =
        std::fs::read_to_string(std::env::var_os("LEANFISH_PROJECTIONS").unwrap()).unwrap();
    let records: Vec<Value> = export
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let (arena, decoder) = decode(&records);
    let id = |expr| arena.resolve(expr).unwrap();
    let name = |value| decoder.name(index(value)).unwrap();
    let exprs: Vec<_> = records
        .iter()
        .filter(|row| row.get("ie").is_some())
        .collect();
    let telescope = |mut root: u32, binder: &str| {
        let mut domains = Vec::new();
        while let Some(binding) = exprs[root as usize].get(binder) {
            domains.push(id(index(&binding["type"])));
            root = index(&binding["body"]);
        }
        (domains, root)
    };
    let spine = |mut root: u32| {
        let mut args = Vec::new();
        while let Some(app) = exprs[root as usize].get("app") {
            args.push(index(&app["arg"]));
            root = index(&app["fn"]);
        }
        args.reverse();
        (&exprs[root as usize]["const"], args)
    };
    let group = |key: &str, head: NameId| {
        records
            .iter()
            .filter_map(|row| row.get("inductive"))
            .find(|group| name(&group[key][0]["name"]) == head)
            .unwrap()
    };
    let variable = |expr| match *arena.get(expr) {
        Expr::BVar(var) => var,
        _ => panic!("expected a local variable"),
    };
    let theorems: Vec<_> = records.iter().filter_map(|row| row.get("thm")).collect();
    assert_eq!(theorems.len(), 2);
    let mut compared = 0;
    let mut first = None;
    for theorem in theorems {
        let (domains, equality) = telescope(index(&theorem["type"]), "forallE");
        let (_, equation) = spine(equality);
        let [result, lhs, rhs] = equation[..] else {
            panic!("expected Eq")
        };
        let (accessor, arguments) = spine(lhs);
        let [alpha, beta, receiver] = arguments[..] else {
            panic!("expected pair accessor")
        };
        let definition = records
            .iter()
            .filter_map(|row| row.get("def"))
            .find(|decl| decl["name"] == accessor["name"])
            .unwrap();
        let (_, body) = telescope(index(&definition["value"]), "lam");
        let mut payload = exprs[body as usize]["proj"].clone();
        assert_eq!(variable(id(index(&payload["struct"]))), 0);
        payload["struct"] = json!(receiver);

        let params: [u32; 2] = serde_json::from_value(theorem["levelParams"].clone()).unwrap();
        let mut scope = Scope::new(
            &arena.levels,
            &params.map(|param| decoder.name(param).unwrap()),
        )
        .unwrap();
        let mut sort = |expr| match *arena.get(expr) {
            Expr::Sort(level) => scope.sort(level).unwrap(),
            _ => panic!("expected parameter sort"),
        };
        let context: Vec<_> = domains
            .into_iter()
            .map(|domain| match arena.get(domain) {
                Expr::Sort(_) => Sort(sort(domain)),
                _ => Var(variable(domain)),
            })
            .collect();
        let levels: [u32; 2] = serde_json::from_value(accessor["us"].clone()).unwrap();
        let levels = levels.map(|level| arena.levels.resolve(level).unwrap());

        let mut compare = |payload: &Value, expected| {
            let projection = decoder
                .projection(&arena, serde_json::from_value(payload.clone()).unwrap())
                .unwrap();
            let descriptor = group("types", projection.0);
            let ctor = &descriptor["ctors"][0];
            assert_eq!(ctor["levelParams"], theorem["levelParams"]);
            let (signature, _) = telescope(index(&ctor["type"]), "forallE");
            let data = DataStructure {
                name: name(&descriptor["types"][0]["name"]),
                constructor: name(&ctor["name"]),
                levels: &levels,
                parameter_sorts: &[sort(signature[0]), sort(signature[1])],
                fields: &signature[2..],
            };

            let (head, args) = spine(index(&payload["struct"]));
            assert_eq!(head["us"], accessor["us"]);
            assert_eq!(args[..2], [alpha, beta]);
            let args: Vec<_> = args.into_iter().map(id).collect();
            let constructor = Application {
                head: name(&head["name"]),
                levels: &levels,
                args: &args,
            };
            let ty = Application {
                head: name(&group("ctors", constructor.head)["types"][0]["name"]),
                levels: &levels,
                args: &args[..2],
            };
            let actual = project(
                &arena,
                Some(&data),
                projection,
                |expr| {
                    assert_eq!(expr, id(index(&payload["struct"])));
                    Ok(Receiver {
                        ty,
                        constructor: Some(constructor),
                    })
                },
                |arg| Ok(vec![lookup(&context, variable(arg)).unwrap()]),
            );
            assert_eq!(actual, expected);
            replay(&records, lhs, payload, actual.is_ok());
            compared += 1;
        };

        compare(
            &payload,
            Ok((vec![Var(variable(id(result)))], Some(id(rhs)))),
        );
        if let Some((owner, other)) = first {
            assert_ne!(payload["typeName"], owner);
            assert_ne!(receiver, other);
            for (key, value, reason) in [
                ("idx", 2, "projection index out of range"),
                ("struct", other, "projection receiver type mismatch"),
                ("typeName", owner, "projection receiver type mismatch"),
            ] {
                let mut changed = payload.clone();
                changed[key] = json!(value);
                compare(&changed, Err(Invalid(reason)));
            }
        } else {
            first = Some((index(&payload["typeName"]), receiver));
        }
    }
    assert_eq!(compared, 5);
}
