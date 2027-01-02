use super::{append, binder, verdict};
use serde_json::{Value, json};

const EXPORT: &str = include_str!("../fixtures/recursive.ndjson");

fn unary() -> &'static str {
    EXPORT.split_once("{\"in\":12,").unwrap().0
}

fn unary_group() -> (&'static str, Value) {
    let record = unary().lines().last().unwrap();
    let prefix = &unary()[..unary().len() - record.len() - 1];
    (prefix, serde_json::from_str(record).unwrap())
}

fn families() -> String {
    EXPORT
        .lines()
        .filter(|line| !line.starts_with("{\"def\":"))
        .map(|line| format!("{line}\n"))
        .collect()
}

fn edit(input: &str, before: &str, after: &str, category: &str) {
    assert!(input.contains(before));
    verdict(&input.replacen(before, after, 1), category);
}

#[test]
fn direct_families_and_renamings() {
    verdict(unary(), "");
    let groups = families();
    verdict(&groups, "");
    verdict(
        &groups
            .replace("Tally", "Height")
            .replace("tick", "next")
            .replace("Strand", "Spine")
            .replace("empty", "end"),
        "",
    );
    verdict(EXPORT, "");
    verdict(
        &append(unary(), &[super::definitions::definition(4, 0, 1)]),
        "",
    );
}

#[test]
fn recursive_family_as_a_checked_type() {
    let start = super::definitions::definition(4, 1, 6);
    verdict(&append(unary(), &[start]), "");
    let tick = super::definitions::definition(4, 1, 11);
    verdict(&append(unary(), &[tick]), "invalid");
}

#[test]
fn constructor_domain_checks_the_parameter_context_and_unused_let_value() {
    let (prefix, record) = EXPORT.trim_end().rsplit_once('\n').unwrap();
    let mut group: Value = serde_json::from_str(record).unwrap();
    group["inductive"]["ctors"][0]["type"] = json!(210);
    let input = |value| {
        append(
            &format!("{prefix}\n"),
            &[
                json!({"ie":208,"letE":{"name":14,"type":55,"value":value,"body":55,"nondep":true}}),
                binder(209, "forallE", 208, 134),
                binder(210, "forallE", 55, 209),
                group.clone(),
            ],
        )
    };
    verdict(&input(5), "");
    verdict(&input(12), "invalid");
    verdict(&input(55), "invalid");
}

#[test]
fn constructor_tags_determine_minor_order() {
    let (prefix, mut group) = unary_group();
    group["inductive"]["ctors"]
        .as_array_mut()
        .unwrap()
        .reverse();
    verdict(&append(prefix, std::slice::from_ref(&group)), "");
    group["inductive"]["recs"][0]["rules"]
        .as_array_mut()
        .unwrap()
        .reverse();
    verdict(&append(prefix, &[group]), "invalid");
}

#[test]
fn recursive_fields_and_results() {
    let (prefix, mut group) = unary_group();
    group["inductive"]["ctors"][1]["type"] = json!(36);
    let negative = append(prefix, &[binder(36, "forallE", 2, 1), group]);
    assert!(verdict(&negative, "invalid").contains("negative"));
    edit(
        unary(),
        r#""body":1,"name":4"#,
        r#""body":0,"name":4"#,
        "invalid",
    );
    let groups = families();
    for (before, after) in [
        (r#""arg":12,"fn":57"#, r#""arg":5,"fn":57"#),
        (r#""arg":8,"fn":57"#, r#""arg":12,"fn":57"#),
        (
            r#""name":33,"type":55},"ie":64"#,
            r#""name":33,"type":0},"ie":64"#,
        ),
        (r#""name":32,"us":[2]"#, r#""name":32,"us":[3]"#),
    ] {
        edit(&groups, before, after, "invalid");
    }
    edit(
        &groups,
        r#""arg":12,"fn":57"#,
        r#""arg":58,"fn":57"#,
        "invalid",
    );
    edit(
        &groups,
        r#""type":138},"ie":145"#,
        r#""type":60},"ie":145"#,
        "invalid",
    );
}

#[test]
fn recursive_schema_rejects_let_wrapped_results_and_rules() {
    let (prefix, group) = unary_group();
    for (path, reason) in [
        ("/inductive/ctors/0/type", "expected inductive family"),
        (
            "/inductive/recs/0/rules/1/rhs",
            "inductive eliminator or rule",
        ),
    ] {
        let mut wrapped = group.clone();
        let term = wrapped.pointer_mut(path).unwrap();
        let body = serde_json::from_value(term.take()).unwrap();
        *term = json!(36);
        let input = append(prefix, &[super::lets::binding(36, 0, 1, body), wrapped]);
        assert!(verdict(&input, "invalid").contains(reason));
    }
}

#[test]
fn forged_eliminators_and_computation() {
    for (before, after) in [
        (r#""arg":5,"fn":29"#, r#""arg":6,"fn":29"#),
        (r#""arg":5,"fn":29"#, r#""arg":12,"fn":29"#),
        (r#""arg":5,"fn":10"#, r#""arg":8,"fn":10"#),
        (r#""arg":5,"fn":8"#, r#""arg":6,"fn":8"#),
        (r#""name":5,"us":[2]"#, r#""name":5,"us":[1]"#),
        (r#""rhs":35"#, r#""rhs":24"#),
        (r#""arg":8,"fn":195"#, r#""arg":5,"fn":195"#),
    ] {
        edit(&families(), before, after, "invalid");
    }
}

#[test]
fn outside_direct_fragment() {
    for flag in [
        "isUnsafe",
        "hasProjections",
        "hasEta",
        "isK",
        "isImpredicative",
        "k",
    ] {
        edit(
            unary(),
            &format!(r#""{flag}":false"#),
            &format!(r#""{flag}":true"#),
            if flag == "isUnsafe" {
                "unsupported"
            } else {
                "invalid"
            },
        );
    }
    edit(
        unary(),
        r#""isRec":true"#,
        r#""isRec":false"#,
        "unsupported",
    );
    edit(
        unary(),
        r#""numNested":0"#,
        r#""numNested":1"#,
        "unsupported",
    );
    edit(unary(), r#""isUnsafe":false,"#, "", "malformed");
    edit(unary(), r#""rhs":35"#, r#""extra":0,"rhs":35"#, "malformed");
}
