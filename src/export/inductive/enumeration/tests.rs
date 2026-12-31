use super::*;
use crate::export::{Line, OtherExpr};
use serde_json::{Value, json};

const SWITCH: &str = include_str!("../../../../tests/fixtures/enumeration.ndjson");
const INDUCTIVES: &str = include_str!("../../../../tests/fixtures/inductives.ndjson");

fn groups(input: &str) -> Vec<Result<(), CheckError>> {
    visit_groups(input, &HashSet::new(), |_| {})
}

fn visit_groups(
    input: &str,
    declarations: &HashSet<NameId>,
    mut receive: impl FnMut(&[&DeclRefs]),
) -> Vec<Result<(), CheckError>> {
    let mut decoder = Decoder::new(&[][..]);
    let mut arena = Arena::default();
    let mut constants = Vec::new();
    let mut params = Vec::new();
    let mut results = Vec::new();
    for record in input.lines() {
        let line: Line = serde_json::from_str(record).unwrap();
        match line {
            Line::Inductive {
                inductive: Object(group),
            } => {
                let checked = check(
                    &group,
                    &decoder,
                    &arena,
                    declarations,
                    |id| {
                        constants
                            .iter()
                            .find_map(|&(key, name)| (id == key).then_some(name))
                    },
                    |id| {
                        params
                            .iter()
                            .find_map(|&(key, name)| (id == key).then_some(name))
                    },
                );
                results.push(checked.map(|members| receive(&members)));
            }
            Line::OtherExpr {
                ie,
                expr: OtherExpr::Const(Object(constant)),
            } => {
                let name = decoder.name(constant.name).unwrap();
                for &level in &constant.us {
                    arena.levels.resolve(level).unwrap();
                }
                let slot = arena.push(ie, Expr::BVar(usize::MAX)).unwrap();
                if constant.us.is_empty() && name != NameId(0) {
                    constants.push((slot, name));
                }
            }
            Line::Definition { .. } | Line::Theorem { .. } => break,
            _ => {
                decoder.input = record.as_bytes();
                decoder.next_record(&mut arena).unwrap().unwrap();
                if let Line::Param { il, param } = line {
                    params.push((
                        arena.levels.resolve(il).unwrap(),
                        decoder.name(param).unwrap(),
                    ));
                }
            }
        }
    }
    results
}

#[test]
fn empty_and_two_constructors() {
    let [empty, recursive, prop] = groups(INDUCTIVES).try_into().unwrap();
    assert_eq!(empty, Ok(()));
    assert!(matches!(recursive, Err(Unsupported(_))));
    assert_eq!(prop, Ok(()));
    assert_eq!(groups(SWITCH), [Ok(())]);
    assert!(matches!(
        crate::check_export(SWITCH.as_bytes()),
        Err(Unsupported(_))
    ));
}

fn edit(mut update: impl FnMut(&mut Value)) -> String {
    SWITCH
        .lines()
        .map(|line| {
            let mut record: Value = serde_json::from_str(line).unwrap();
            update(&mut record);
            record.to_string()
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn change(path: &str, value: Value) -> String {
    edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            *group.pointer_mut(path).unwrap() = value.clone();
        }
    })
}

#[test]
fn handoff_only_after_the_final_rule() {
    let declarations = HashSet::new();
    let mut batches = Vec::new();
    let mut receive = |members: &[&DeclRefs]| {
        batches.push(members.iter().map(|decl| decl.name).collect::<Vec<_>>());
    };
    visit_groups(INDUCTIVES, &declarations, &mut receive);
    let reversed = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["ctors"].as_array_mut().unwrap().reverse();
        }
    });
    assert_eq!(
        visit_groups(&reversed, &declarations, &mut receive),
        [Ok(())]
    );
    let forged = change("/recs/0/rules/1/rhs", json!(18));
    assert_eq!(
        visit_groups(&forged, &declarations, receive),
        [Err(Invalid("incorrect enumeration branch"))]
    );
    assert_eq!(
        batches,
        [vec![1, 2], vec![17, 18, 19, 20], vec![1, 2, 3, 4]]
    );
}

#[test]
fn recursor_collision_withholds_the_entire_group() {
    let duplicate = Err(Invalid("duplicate declaration name"));
    let declarations = HashSet::from([NameId(2)]);
    let mut delivered = Vec::new();
    let results = visit_groups(INDUCTIVES, &declarations, |members| {
        delivered.extend(members.iter().map(|decl| decl.name));
    });
    assert_eq!(results[0], duplicate);
    assert_eq!(delivered, [17, 18, 19, 20]);
    assert_eq!(declarations, HashSet::from([NameId(2)]));

    let alias = change("/recs/0/name", json!(6));
    let mut records: Vec<_> = alias.lines().collect();
    records.insert(records.len() - 1, r#"{"in":6,"str":{"pre":1,"str":"rec"}}"#);
    let alias = records.join("\n");
    assert_eq!(groups(&alias), [Ok(())]);
    for occupied in 1..=4 {
        let declarations = HashSet::from([NameId(occupied)]);
        let results = visit_groups(&alias, &declarations, |_| panic!("partial handoff"));
        assert_eq!(results[0], duplicate);
        assert_eq!(declarations, HashSet::from([NameId(occupied)]));
    }
}

#[test]
fn forged_reductions_and_signatures() {
    for (path, value) in [
        ("/recs/0/rules/0/rhs", json!(21)),
        ("/recs/0/rules/1/rhs", json!(18)),
        ("/recs/0/rules/1/rhs", json!(3)),
        ("/recs/0/rules", json!([])),
        ("/recs/0/rules", json!([{"ctor":2,"rhs":18,"nfields":0}])),
        (
            "/recs/0/rules",
            json!([{"ctor":3,"rhs":18,"nfields":0},{"ctor":2,"rhs":21,"nfields":0}]),
        ),
        ("/ctors/0/cidx", json!(1)),
        ("/ctors/1/type", json!(2)),
        ("/recs/0/levelParams", json!([1])),
        ("/types/0/hasLargeElim", json!(false)),
    ] {
        let input = change(path, value).replace("Switch", "Bool");
        assert!(
            matches!(&groups(&input)[..], [Err(Invalid(_) | Malformed(_))]),
            "{path}"
        );
    }
}

#[test]
fn check_every_binder_and_the_major() {
    for (id, path, value) in [
        (0, "/sort", 0),
        (4, "/sort", 1),
        (7, "/bvar", 2),
        (8, "/app/arg", 3),
        (9, "/app/fn", 5),
        (10, "/app/arg", 6),
        (11, "/forallE/type", 2),
        (11, "/forallE/body", 0),
        (12, "/forallE/type", 3),
        (14, "/forallE/type", 9),
        (16, "/lam/type", 8),
        (17, "/lam/type", 9),
        (18, "/lam/type", 0),
        (20, "/lam/body", 5),
    ] {
        let input = edit(|record| {
            if record["ie"] == id {
                *record.pointer_mut(path).unwrap() = json!(value);
            }
        });
        assert!(
            matches!(&groups(&input)[..], [Err(Invalid(_))]),
            "{id}: {path}"
        );
        assert!(matches!(
            crate::check_export(input.as_bytes()),
            Err(Unsupported(_))
        ));
    }
}

#[test]
fn short_product_ending_in_application_still_needs_reduction() {
    let short = edit(|record| {
        if record["ie"] == 14 {
            record["forallE"]["body"] = json!(12);
        }
    });
    assert_eq!(
        groups(&short),
        [Err(Unsupported("inductive arity requires reduction"))]
    );
}

#[test]
fn match_by_canonical_tag_not_storage_order() {
    let reordered = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["ctors"].as_array_mut().unwrap().reverse();
            group["recs"][0]["rules"].as_array_mut().unwrap().reverse();
        }
    });
    assert_eq!(groups(&reordered), [Ok(())]);
    let swapped = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["types"][0]["ctors"] = json!([3, 2]);
            group["ctors"][0]["cidx"] = json!(1);
            group["ctors"][1]["cidx"] = json!(0);
        }
    });
    assert!(matches!(&groups(&swapped)[..], [Err(Invalid(_))]));
}

#[test]
fn only_bare_canonical_constants_can_name_constructors() {
    let alias = edit(|record| {
        if record["ie"] == 2 {
            record["const"]["name"] = json!(6);
        }
    });
    let mut records: Vec<_> = alias.lines().collect();
    records.insert(6, r#"{"in":6,"str":{"pre":1,"str":"off"}}"#);
    assert_eq!(groups(&records.join("\n")), [Ok(())]);
    let with_levels = edit(|record| {
        if record["ie"] == 2 {
            record["const"]["us"] = json!([1]);
        }
    });
    assert!(matches!(&groups(&with_levels)[..], [Err(Invalid(_))]));
}

#[test]
fn claimed_small_elimination_cannot_hide_missing_rules() {
    let hidden = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["types"][0]["hasLargeElim"] = json!(false);
            group["recs"][0]["levelParams"] = json!([]);
            group["recs"][0]["rules"] = json!([]);
        }
    });
    assert_eq!(
        groups(&hidden),
        [Err(Invalid("incorrect enumeration elimination"))]
    );
}

#[test]
fn unsupported_flags_never_grant_elimination() {
    for path in [
        "/types/0/isUnsafe",
        "/types/0/isRec",
        "/types/0/isK",
        "/types/0/hasEta",
        "/types/0/hasProjections",
        "/types/0/isImpredicative",
        "/recs/0/k",
        "/recs/0/isUnsafe",
        "/ctors/1/isUnsafe",
    ] {
        assert!(
            matches!(
                &groups(&change(path, json!(true)))[..],
                [Err(Unsupported(_))]
            ),
            "{path}"
        );
    }
}

#[test]
#[ignore = "supply a Lean export on stdin to inspect isolated groups"]
fn inspect_enumerations() {
    let input = std::io::read_to_string(std::io::stdin()).unwrap();
    let results = groups(&input);
    assert!(!results.is_empty());
    for result in results {
        println!("isolated group: {result:?}");
    }
}
