#[path = "../examples/recursive/main.rs"]
mod recursive;

use leanfish::CheckError::{self, Invalid, Malformed, Unsupported};
use recursive::equation::{Argument, CheckedBranch, SuppliedRule, check_rule};
use recursive::input::{Node, Record, Tables, array};
use recursive::syntax::Term::{Const, Sort, Var};
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

const TOKEN: &str = include_str!("fixtures/rule-Token.ndjson");
const FLAG: &str = include_str!("fixtures/rule-Flag.ndjson");
const FORK: &str = include_str!("fixtures/rule-Fork.ndjson");
const WEST: &str = include_str!("fixtures/rule-West.ndjson");
const MISMATCH: CheckError = Invalid("computation rule");

fn fixture(input: &str) -> Result<(Tables, Value), CheckError> {
    let mut tables = Tables::default();
    let mut group = Value::Null;
    for line in input.lines().skip(1) {
        let Record(record) = serde_json::from_str(line).unwrap();
        if let Some(inductive) = record.get("inductive") {
            group = inductive.clone();
        } else {
            tables.push(&record)?;
        }
    }
    Ok((tables, group))
}

fn single(input: &str) -> Result<(), CheckError> {
    let (tables, group) = fixture(input)?;
    let [ty] = array(&group["types"])? else {
        return Err(Unsupported("single family"));
    };
    if ty["numNested"] != 0 || ty["numIndices"] != 0 || ty["numParams"] != 0 {
        return Err(Unsupported("simple telescope"));
    }
    let owner = tables.name(&ty["name"])?;
    let family = Const(owner, vec![]);
    let [ctor] = array(&group["ctors"])? else {
        return Err(Unsupported("single constructor"));
    };
    let constructor = tables.name(&ctor["name"])?;
    let mut result = tables.expr(&ctor["type"])?;
    let mut fields = Vec::new();
    let mut constructed = Const(constructor, vec![]);
    if let Node::Pi(domain, body) = tables.nodes[result] {
        let Node::Const(external, ref args) = tables.nodes[domain] else {
            return Err(Unsupported("field typing"));
        };
        if external == owner || !args.is_empty() {
            return Err(Unsupported("recursive target"));
        }
        fields.push(Const(external, vec![]));
        constructed = constructed.app(Var(1));
        result = body;
    }
    if !family.matches(&tables.nodes, result, fields.len()) {
        return Err(Unsupported("constructor result conversion"));
    }
    let [rec] = array(&group["recs"])? else {
        return Err(Unsupported("single eliminator"));
    };
    let level = tables.level(json!({"param":tables.name(&rec["levelParams"][0])?}))?;
    let prefix = [
        Sort(level).pi(std::slice::from_ref(&family)),
        Var(0).app(constructed).pi(&fields),
    ];
    let expected = Var(0).app(Var(2)).pi(&[family]).pi(&prefix);
    if !expected.matches(&tables.nodes, tables.expr(&rec["type"])?, 0) {
        return Err(Unsupported("eliminator type conversion"));
    }
    let fields: Vec<_> = fields.into_iter().map(|ty| (ty, Argument::Plain)).collect();
    let branch = CheckedBranch {
        constructor,
        prefix: &prefix,
        minor: 1,
        fields: &fields,
    };
    let [rule] = array(&rec["rules"])? else {
        return Err(Invalid("rule count"));
    };
    check_rule(&tables, &branch, SuppliedRule::resolve(&tables, rule)?)
}

fn edit(input: &str, changes: &[(usize, &str, usize)]) -> String {
    let mut output = String::new();
    let mut count = 0;
    for line in input.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        for &(id, path, replacement) in changes {
            if record["ie"] == id {
                let slot = record.pointer_mut(path).unwrap();
                assert_ne!(*slot, replacement);
                *slot = json!(replacement);
                count += 1;
            }
        }
        output.push_str(&record.to_string());
        output.push('\n');
    }
    assert_eq!(count, changes.len());
    output
}

fn reject_release(input: &str) {
    assert_eq!(
        leanfish::check_export(input.as_bytes()),
        Err(Invalid("inductive eliminator or rule"))
    );
}

fn reject(input: &str, result: Result<(), CheckError>) {
    assert_eq!(result, Err(MISMATCH));
    if let Some(leanchecker) = std::env::var_os("LEANFISH_RULE_LEANCHECKER") {
        let mut child = Command::new(leanchecker)
            .args(["--from-export", "/dev/stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stdout).contains("Invalid recursor"),
            "{output:?}"
        );
    }
}

#[test]
fn shared_equation_contract() {
    assert_eq!(single(FLAG), Ok(()));
    assert_eq!(recursive::validate(FORK.as_bytes()), Ok((1, 0)));
}

fn token_body(extra: &[Value]) -> String {
    let mut records: Vec<Value> = TOKEN
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let mut group = records.pop().unwrap();
    let mut outer = records.pop().unwrap();
    let mut inner = records.pop().unwrap();
    let next = inner["ie"].as_u64().unwrap() + extra.len() as u64;
    inner["ie"] = json!(next);
    inner["lam"]["body"] = json!(next - 1);
    outer["ie"] = json!(next + 1);
    outer["lam"]["body"] = json!(next);
    group["inductive"]["recs"][0]["rules"][0]["rhs"] = json!(next + 1);
    records.extend_from_slice(extra);
    records.extend([inner, outer, group]);
    records.iter().map(|record| format!("{record}\n")).collect()
}

#[test]
fn nullary_minor_equation() {
    assert_eq!(single(TOKEN), Ok(()));
    let renamed = TOKEN
        .replace("Token", "Badge")
        .replace("issue", "stamp")
        .replace("motive", "goal");
    assert_eq!(single(&renamed), Ok(()));
    let distinct = token_body(&[json!({"ie":12, "bvar":0})]);
    assert_eq!(single(&distinct), Ok(()));
}

#[test]
fn forged_nullary_rhs() {
    let input = edit(TOKEN, &[(12, "/lam/body", 5)]);
    reject(&input, single(&input));
}

#[test]
fn ill_founded_call() {
    let input = token_body(&[
        json!({"ie":12,"const":{"name":3,"us":[2]}}),
        json!({"ie":13,"bvar":1}),
        json!({"ie":14,"app":{"fn":12,"arg":13}}),
        json!({"ie":15,"app":{"fn":14,"arg":4}}),
        json!({"ie":16,"app":{"fn":15,"arg":5}}),
    ]);
    reject_release(&input);
    reject(&input, single(&input));
}

#[test]
fn wrong_field_argument() {
    let input = edit(FLAG, &[(34, "/app/arg", 8)]);
    reject_release(&input);
    reject(&input, single(&input));
}

fn rejects(changes: &[(usize, &str, usize)]) {
    let input = edit(FORK, changes);
    reject_release(&input);
    reject(&input, recursive::validate(input.as_bytes()).map(|_| ()));
}

#[test]
fn recursive_argument_order() {
    assert_eq!(recursive::validate(FORK.as_bytes()), Ok((1, 0)));
    rejects(&[(49, "/app/arg", 3), (51, "/app/arg", 7)]);
    rejects(&[(57, "/app/arg", 3), (59, "/app/arg", 7)]);
    rejects(&[(60, "/app/arg", 57)]);
    rejects(&[(61, "/lam/body", 58)]);
    rejects(&[(57, "/app/arg", 6)]);
}

#[test]
fn exact_equation_spine() {
    for change in [
        (49, "/app/fn", 20),
        (62, "/lam/type", 23),
        (63, "/lam/type", 8),
        (52, "/const/name", 5),
        (52, "/const/us/0", 1),
        (54, "/app/arg", 20),
        (55, "/app/fn", 53),
    ] {
        rejects(&[change]);
    }
}

fn link_equation(tables: &Tables, group: &Value) -> Result<(), CheckError> {
    let west = tables.name(&group["types"][0]["name"])?;
    let east = tables.name(&group["types"][1]["name"])?;
    let link = tables.name(&group["ctors"][0]["name"])?;
    let stop = tables.name(&group["ctors"][1]["name"])?;
    let back = tables.name(&group["ctors"][2]["name"])?;
    let recursors = array(&group["recs"])?;
    let member = |id: usize| {
        recursors
            .iter()
            .find(|rec| rec["name"] == id)
            .ok_or(Unsupported("member recursor"))
    };
    let rec = member(tables.recursor(west)?)?;
    let target = tables.recursor(east)?;
    let sibling = member(target)?;
    let level = tables.level(json!({"param":tables.name(&rec["levelParams"][0])?}))?;
    let prefix = [
        Sort(level).pi(&[Const(west, vec![])]),
        Sort(level).pi(&[Const(east, vec![])]),
        Var(0)
            .app(Const(link, vec![]).app(Var(2)))
            .pi(&[Const(east, vec![]), Var(1).app(Var(2))]),
        Var(1).app(Const(stop, vec![])),
        Var(1)
            .app(Const(back, vec![]).app(Var(4)))
            .pi(&[Const(west, vec![]), Var(0).app(Var(4))]),
    ];
    for (slot, owner, eliminator) in [(0, west, rec), (1, east, sibling)] {
        let expected = Var(slot)
            .app(Var(5))
            .pi(&[Const(owner, vec![])])
            .pi(&prefix);
        if eliminator["levelParams"] != rec["levelParams"]
            || !expected.matches(&tables.nodes, tables.expr(&eliminator["type"])?, 0)
        {
            return Err(Unsupported("member signature"));
        }
    }
    let branch = CheckedBranch {
        constructor: link,
        prefix: &prefix,
        minor: 2,
        fields: &[(
            Const(east, vec![]),
            Argument::Direct {
                recursor: target,
                levels: &[level],
            },
        )],
    };
    check_rule(
        tables,
        &branch,
        SuppliedRule::resolve(tables, &rec["rules"][0])?,
    )
}

#[test]
fn member_target_identity() {
    let (tables, mut group) = fixture(WEST).unwrap();
    assert_eq!(link_equation(&tables, &group), Ok(()));
    group["recs"].as_array_mut().unwrap().reverse();
    assert_eq!(link_equation(&tables, &group), Ok(()));
    let input = edit(WEST, &[(35, "/const/name", 7)]);
    reject_release(&input);
    let (tables, group) = fixture(&input).unwrap();
    reject(&input, link_equation(&tables, &group));
}

#[test]
fn unresolved_prerequisites() {
    let (tables, mut group) = fixture(WEST).unwrap();
    group["recs"].as_array_mut().unwrap().pop();
    assert_eq!(
        link_equation(&tables, &group),
        Err(Unsupported("member recursor"))
    );
    assert_eq!(
        single(&edit(FLAG, &[(23, "/forallE/type", 0)])),
        Err(Unsupported("field typing"))
    );
    assert_eq!(
        single(&edit(FLAG, &[(23, "/forallE/type", 22)])),
        Err(Unsupported("recursive target"))
    );
    assert_eq!(
        single(&edit(TOKEN, &[(9, "/forallE/type", 0)])),
        Err(Unsupported("eliminator type conversion"))
    );
    let nested = TOKEN.replace(r#""numNested":0"#, r#""numNested":1"#);
    assert!(matches!(single(&nested), Err(Unsupported(_))));
    assert_eq!(
        leanfish::check_export(nested.as_bytes()),
        Err(Unsupported("nested inductive recursors"))
    );
    assert!(matches!(
        single(&edit(TOKEN, &[(12, "/lam/body", 12)])),
        Err(Malformed(_))
    ));
}

#[test]
fn authorization_boundary() {
    assert_eq!(leanfish::check_export(FORK.as_bytes()), Ok(()));
    assert_eq!(leanfish::check_export(TOKEN.as_bytes()), Ok(()));
    assert_eq!(leanfish::check_export(FLAG.as_bytes()), Ok(()));
    assert_eq!(leanfish::check_export(WEST.as_bytes()), Ok(()));
    let forged = edit(TOKEN, &[(12, "/lam/body", 5)]);
    reject_release(&forged);
}
