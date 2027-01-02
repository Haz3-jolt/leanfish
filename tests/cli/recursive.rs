use super::{app, append, binder, compare, definitions::definition, verdict};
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

fn selected_branch(pointwise: bool, discarded: impl Fn(u32, u32) -> u32) -> String {
    let (prefix, group) = include_str!("../fixtures/Branch.ndjson")
        .trim_end()
        .rsplit_once('\n')
        .unwrap();
    let mut record: Value = serde_json::from_str(group).unwrap();
    let group = &mut record["inductive"];
    group["ctors"][1]["type"] = json!(65);
    let rec = &mut group["recs"][0];
    rec["type"] = json!(75);
    rec["rules"][0]["rhs"] = json!(79);
    rec["rules"][1]["rhs"] = json!(95);
    let mut selector = definition(19, 56, 58);
    selector["def"]["levelParams"] = json!([2]);
    let field = |start, target, parameter, domain| {
        [
            app(start, 59, target),
            app(
                start + 1,
                start,
                discarded(target, if pointwise { parameter } else { domain }),
            ),
            binder(start + 2, "forallE", domain, start + 1),
        ]
    };
    let mut nodes = vec![
        json!({"in":19,"str":{"pre":0,"str":"chooseType"}}),
        binder(56, "forallE", 0, 1),
        binder(57, "lam", 0, 6),
        binder(58, "lam", 0, 57),
        selector,
        json!({"ie":59,"const":{"name":19,"us":[1]}}),
        app(60, 2, 16),
    ];
    nodes.extend(field(61, if pointwise { 7 } else { 4 }, 6, 3));
    nodes.extend([
        binder(64, "forallE", if pointwise { 63 } else { 62 }, 7),
        binder(65, "forallE", 0, 64),
    ]);
    nodes.extend(field(66, if pointwise { 18 } else { 60 }, 17, 16));
    nodes.extend([
        app(69, 16, 3),
        binder(70, "forallE", if pointwise { 22 } else { 69 }, 27),
        binder(71, "forallE", if pointwise { 68 } else { 67 }, 70),
        binder(72, "forallE", 71, 31),
        binder(73, "forallE", 15, 72),
        binder(74, "forallE", 12, 73),
        binder(75, "forallE", 0, 74),
        binder(76, "lam", 71, 6),
        binder(77, "lam", 15, 76),
        binder(78, "lam", 12, 77),
        binder(79, "lam", 0, 78),
    ]);
    nodes.extend(field(80, if pointwise { 40 } else { 18 }, 24, 17));
    nodes.extend([
        app(83, 42, 24),
        app(84, 83, 17),
        app(85, 84, 16),
        app(86, 85, 6),
        app(87, 86, 3),
        app(88, 47, 20),
        binder(89, "lam", 24, 88),
        app(90, 20, if pointwise { 89 } else { 87 }),
        binder(91, "lam", if pointwise { 82 } else { 81 }, 90),
        binder(92, "lam", 71, 91),
        binder(93, "lam", 15, 92),
        binder(94, "lam", 12, 93),
        binder(95, "lam", 0, 94),
        record,
    ]);
    append(&format!("{prefix}\n"), &nodes)
}

#[test]
fn selector_recursive_targets() {
    let check = |valid: String, operand: Value, forged: Value| {
        compare(&valid, "", 0);
        let invalid = valid.replace(&operand.to_string(), &forged.to_string());
        assert_ne!(invalid, valid);
        compare(&invalid, "invalid", 1);
        verdict(&format!("{valid}{{}}\n"), "malformed");
    };
    let repeated = |target, _| target;
    check(
        selected_branch(false, repeated),
        app(87, 86, 3),
        app(87, 86, 6),
    );
    for pointwise in [
        selected_branch(true, repeated),
        selected_branch(true, |_, param| param),
    ] {
        check(pointwise, app(88, 47, 20), app(88, 47, 3));
    }
}

#[test]
fn selector_preserves_original_typing_and_positivity() {
    let valid = selected_branch(true, |_, param| param);
    let select_second = valid.replace(
        &binder(57, "lam", 0, 6).to_string(),
        &binder(57, "lam", 0, 3).to_string(),
    );
    assert!(verdict(&select_second, "unsupported").contains("nested recursive occurrence"));
    let negative = valid.replace(
        &binder(63, "forallE", 3, 62).to_string(),
        &binder(63, "forallE", 4, 62).to_string(),
    );
    assert!(verdict(&negative, "invalid").contains("negative recursive occurrence"));
    edit(
        &valid,
        &app(61, 59, 7).to_string(),
        &app(61, 59, 4).to_string(),
        "invalid",
    );
    let ill_typed = selected_branch(true, |_, _| 0);
    compare(&ill_typed, "invalid", 1);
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
