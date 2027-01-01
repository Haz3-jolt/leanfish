use super::*;
use crate::{Declarations, check_export, check_records, kernel::PrefixCache};
use serde_json::{Value, json};

const SWITCH: &str = include_str!("../../../../tests/fixtures/enumeration.ndjson");
const APPLICATION: &str = include_str!("../../../../tests/fixtures/enumeration-application.ndjson");
const FORWARD: &str = include_str!("../../../../tests/fixtures/enumeration-forward.ndjson");
const INDUCTIVES: &str = include_str!("../../../../tests/fixtures/inductives.ndjson");

fn publish(input: &str, declarations: &mut Declarations) -> Result<(), CheckError> {
    check_records(
        &mut Decoder::new(input.as_bytes()),
        &mut PrefixCache::default(),
        declarations,
    )
}

#[test]
fn empty_and_two_constructors() {
    let mut declarations = Declarations::new();
    publish(INDUCTIVES, &mut declarations).unwrap();
    assert_eq!(declarations.len(), 10);
    assert!(declarations.contains_key(&NameId(1)));
    assert_eq!(
        declarations[&NameId(2)].recursor,
        Some(Recursor::Enumeration(Box::new(EnumerationRecursor {
            family: NameId(1),
            constructors: Box::new([]),
        })))
    );
    assert_eq!(declarations[&NameId(12)].recursor, Some(Recursor::Direct));
    assert_eq!(
        declarations[&NameId(20)].recursor,
        Some(Recursor::Enumeration(Box::new(EnumerationRecursor {
            family: NameId(17),
            constructors: Box::new([NameId(18), NameId(19)]),
        })))
    );
    assert_eq!(check_export(SWITCH.as_bytes()), Ok(()));
}

#[test]
fn renamed_recursor_universe_cannot_publish() {
    for pre in [0, 1] {
        let input = edit(|record| {
            if record["in"] == 5 {
                record["str"] = json!({"pre": pre, "str": if pre == 0 { "v" } else { "u" }});
            }
        });
        let mut declarations = Declarations::new();
        assert_eq!(
            publish(&input, &mut declarations),
            Err(Invalid("recursor universe"))
        );
        assert!(declarations.is_empty());
    }
}

#[test]
fn constants_follow_the_export_decoder() {
    let legacy = SWITCH.replace("3.2.0", "3.1.0");
    let anonymous = edit(|record| {
        if record["ie"] == 2 {
            record["const"]["name"] = json!(0);
        }
    });
    for (input, expected) in [
        (legacy, Unsupported("3.1.0 constant")),
        (anonymous, Invalid("inductive eliminator or rule")),
    ] {
        let outcome = crate::check_export(input.as_bytes());
        assert_eq!(outcome, Err(expected));
    }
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
    let mut declarations = Declarations::new();
    let forged = change("/recs/0/rules/1/rhs", json!(18));
    assert_eq!(
        publish(&forged, &mut declarations),
        Err(Invalid("inductive eliminator or rule"))
    );
    assert!(declarations.is_empty());
    let reversed = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["ctors"].as_array_mut().unwrap().reverse();
        }
    });
    publish(&reversed, &mut declarations).unwrap();
    assert_eq!(declarations.len(), 4);
    assert_eq!(
        declarations[&NameId(4)].recursor,
        Some(Recursor::Enumeration(Box::new(EnumerationRecursor {
            family: NameId(1),
            constructors: Box::new([NameId(2), NameId(3)]),
        })))
    );
}

#[test]
fn recursor_collision_withholds_the_entire_group() {
    let alias = change("/recs/0/name", json!(6));
    let mut records: Vec<_> = alias.lines().collect();
    records.insert(records.len() - 1, r#"{"in":6,"str":{"pre":1,"str":"rec"}}"#);
    let alias = records.join("\n");
    assert_eq!(check_export(alias.as_bytes()), Ok(()));
    for occupied in 1..=4 {
        let mut declarations = Declarations::new();
        publish(SWITCH, &mut declarations).unwrap();
        declarations.retain(|name, _| *name == NameId(occupied));
        assert_eq!(
            publish(&alias, &mut declarations),
            Err(Invalid("duplicate declaration name"))
        );
        assert_eq!(declarations.len(), 1);
        assert!(declarations.contains_key(&NameId(occupied)));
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
            matches!(
                check_export(input.as_bytes()),
                Err(Invalid(_) | Malformed(_))
            ),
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
            matches!(check_export(input.as_bytes()), Err(Invalid(_))),
            "{id}: {path}"
        );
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
        check_export(short.as_bytes()),
        Err(Unsupported("inductive arity requires reduction"))
    );
}

#[test]
fn constructor_storage_is_unordered_but_rules_follow_tags() {
    let reordered = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["ctors"].as_array_mut().unwrap().reverse();
        }
    });
    assert_eq!(check_export(reordered.as_bytes()), Ok(()));
    let reversed = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["recs"][0]["rules"].as_array_mut().unwrap().reverse();
        }
    });
    assert_eq!(
        check_export(reversed.as_bytes()),
        Err(Invalid("recursor rule order"))
    );
    let swapped = edit(|record| {
        if let Some(group) = record.get_mut("inductive") {
            group["types"][0]["ctors"] = json!([3, 2]);
            group["ctors"][0]["cidx"] = json!(1);
            group["ctors"][1]["cidx"] = json!(0);
        }
    });
    assert!(matches!(check_export(swapped.as_bytes()), Err(Invalid(_))));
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
    assert_eq!(check_export(records.join("\n").as_bytes()), Ok(()));
    let with_levels = edit(|record| {
        if record["ie"] == 2 {
            record["const"]["us"] = json!([1]);
        }
    });
    assert!(matches!(
        check_export(with_levels.as_bytes()),
        Err(Invalid(_))
    ));
}

#[test]
fn small_elimination_requires_prop_motive_and_no_rules_even_for_data() {
    let small = |prop_motive: bool, keep_rules: bool| {
        edit(|record| {
            if prop_motive && record["ie"] == 4 {
                record["sort"] = json!(0);
            }
            if let Some(group) = record.get_mut("inductive") {
                group["types"][0]["hasLargeElim"] = json!(false);
                group["recs"][0]["levelParams"] = json!([]);
                if !keep_rules {
                    group["recs"][0]["rules"] = json!([]);
                }
            }
        })
    };
    assert_eq!(check_export(small(true, false).as_bytes()), Ok(()));
    assert_eq!(
        check_export(small(false, false).as_bytes()),
        Err(Invalid("inductive eliminator or rule"))
    );
    assert_eq!(
        check_export(small(true, true).as_bytes()),
        Err(Invalid("incorrect computation rule count"))
    );
}

#[test]
fn unsupported_flags_never_grant_elimination() {
    for path in [
        "/types/0/isUnsafe",
        "/types/0/isRec",
        "/recs/0/isUnsafe",
        "/ctors/1/isUnsafe",
    ] {
        assert!(
            matches!(
                check_export(change(path, json!(true)).as_bytes()),
                Err(Unsupported(_))
            ),
            "{path}"
        );
    }
    for path in [
        "/types/0/isK",
        "/types/0/hasEta",
        "/types/0/hasProjections",
        "/types/0/isImpredicative",
        "/recs/0/k",
    ] {
        assert!(
            matches!(
                check_export(change(path, json!(true)).as_bytes()),
                Err(Invalid(_))
            ),
            "{path}"
        );
    }
}

#[test]
fn forwarding_requires_the_checked_type_and_identity_arguments() {
    let run = |suffix: &str| check_export(format!("{SWITCH}{suffix}").as_bytes());
    assert_eq!(run(FORWARD), Ok(()));
    assert_eq!(
        run(&FORWARD.replace(r#""value":31"#, r#""value":22"#)),
        Ok(())
    );
    for (from, to) in [
        (r#""arg":24"#, r#""arg":6"#),
        (r#""type":9,"body"#, r#""type":8,"body"#),
        (r#""us":[2]"#, r#""us":[1]"#),
        (r#""us":[2]"#, r#""us":[]"#),
        (r#""levelParams":[5]"#, r#""levelParams":[]"#),
        (r#""type":15"#, r#""type":14"#),
        (r#""name":4"#, r#""name":3"#),
    ] {
        assert!(run(&FORWARD.replace(from, to)).is_err(), "{to}");
    }
}

#[test]
fn reduction_checks_every_minor_and_substitutes_the_selected_type() {
    let run = |suffix: &str| check_export(format!("{SWITCH}{suffix}").as_bytes());
    assert_eq!(run(APPLICATION), Ok(()));
    for (from, to, error) in [
        (
            r#""fn":30,"arg":3"#,
            r#""fn":30,"arg":2"#,
            Invalid("argument type mismatch"),
        ),
        (
            r#""fn":28,"arg":24"#,
            r#""fn":28,"arg":5"#,
            Invalid("enumeration minor type"),
        ),
        (
            r#""fn":30,"arg":3"#,
            r#""fn":30,"arg":1"#,
            Unsupported("product requires conversion"),
        ),
        (
            r#""fn":30,"arg":3"#,
            r#""fn":30,"arg":5"#,
            Unsupported("product requires conversion"),
        ),
        (
            r#""us":[1]"#,
            r#""us":[0]"#,
            Invalid("enumeration elimination universe"),
        ),
        (
            r#""us":[1]"#,
            r#""us":[]"#,
            Invalid("universe arity mismatch"),
        ),
        (
            r#""fn":26,"arg":31"#,
            r#""fn":26,"arg":30"#,
            Unsupported("product requires conversion"),
        ),
    ] {
        assert_eq!(run(&APPLICATION.replace(from, to)), Err(error), "{to}");
    }
}
