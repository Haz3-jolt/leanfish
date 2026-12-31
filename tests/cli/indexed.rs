use super::{Value, append, json, verdict};

const EXPORT: &str = include_str!("../fixtures/indexed.ndjson");

fn through(marker: &str) -> &'static str {
    let start = EXPORT.find(marker).unwrap();
    &EXPORT[..start + EXPORT[start..].find('\n').unwrap() + 1]
}

fn mutate(input: &str, before: &str, after: &str, category: &str) {
    assert_eq!(input.matches(before).count(), 1, "{before}");
    verdict(&input.replace(before, after), category);
}

#[test]
fn renamed_groups_and_computations() {
    let group = through(r#"{"inductive""#);
    verdict(group, "");
    verdict(through(r#"{"def""#), "");
    verdict(through(r#""value":114"#), "");
    verdict(&group.replace("TraceAt", "Eq").replace("here", "refl"), "");
    verdict(&format!("{group}{{"), "malformed");
    verdict(
        &format!("{group}{}", group.lines().last().unwrap()),
        "invalid",
    );
    verdict(EXPORT, "unsupported");
}

#[test]
fn recursor_target_is_generated_from_the_family_universe() {
    let collision = through(r#"{"inductive""#);
    verdict(collision, "");
    mutate(collision, "\"u_1\"", "\"fresh\"", "invalid");

    let ordinary = collision.replace("\"u\"", "\"w\"");
    verdict(&ordinary, "invalid");
    mutate(&ordinary, "\"u_1\"", "\"u\"", "");
    mutate(
        collision,
        r#""pre":0,"str":"u_1""#,
        r#""pre":1,"str":"u_1""#,
        "invalid",
    );
}

#[test]
fn constructor_index_universes_and_eliminator() {
    let group = through(r#"{"inductive""#);
    for (before, after) in [
        (r#""arg":1,"fn":9}"#, r#""arg":2,"fn":9}"#),
        (r#""name":1,"us":[1]"#, r#""name":1,"us":[0]"#),
        (r#""levelParams":[11,2]"#, r#""levelParams":[2,2]"#),
        (r#""ie":17,"sort":2"#, r#""ie":17,"sort":1"#),
        (r#""arg":1,"fn":15"#, r#""arg":2,"fn":15"#),
        (r#""arg":2,"fn":22"#, r#""arg":1,"fn":22"#),
        (r#""arg":1,"fn":28"#, r#""arg":2,"fn":28"#),
        (r#""arg":2,"fn":25"#, r#""arg":1,"fn":25"#),
        (r#""body":1,"name":14"#, r#""body":2,"name":14"#),
        (
            r#""body":38,"name":12,"type":19"#,
            r#""body":38,"name":12,"type":17"#,
        ),
        (r#""rhs":41"#, r#""rhs":37"#),
        (r#""k":true"#, r#""k":false"#),
    ] {
        mutate(group, before, after, "invalid");
    }
    for field in ["types", "ctors", "recs"] {
        let (prefix, last) = group.trim_end().rsplit_once('\n').unwrap();
        let mut record: Value = serde_json::from_str(last).unwrap();
        record["inductive"][field][0]["isUnsafe"] = json!(true);
        verdict(&append(&format!("{prefix}\n"), &[record]), "unsupported");
    }
    verdict(
        &group
            .replace(r#""k":true"#, r#""k":false"#)
            .replace(r#""isK":true"#, r#""isK":false"#),
        "invalid",
    );
    mutate(group, r#""isRec":false"#, r#""isRec":true"#, "unsupported");
    mutate(group, r#""hasEta":false"#, r#""hasEta":true"#, "invalid");
    mutate(
        group,
        r#""hasProjections":false"#,
        r#""hasProjections":true"#,
        "invalid",
    );
    mutate(group, r#""k":true"#, r#""k":true,"k":false"#, "malformed");
    mutate(group, r#""rhs":41"#, r#""rhs":41,"other":1"#, "malformed");
}

#[test]
fn indexed_rules_and_computations_do_not_skip_lets() {
    for (marker, path, index, reason) in [
        (
            r#"{"inductive""#,
            "/inductive/recs/0/rules/0/rhs",
            42,
            "inductive semantics",
        ),
        (r#"{"def""#, "/def/type", 64, "indexed computation"),
    ] {
        let (prefix, last) = through(marker).trim_end().rsplit_once('\n').unwrap();
        let mut record: Value = serde_json::from_str(last).unwrap();
        let term = record.pointer_mut(path).unwrap();
        let body = serde_json::from_value(term.take()).unwrap();
        *term = json!(index);
        let binding = super::lets::binding(index, 0, 1, body);
        let wrapped = append(&format!("{prefix}\n"), &[binding, record]);
        assert!(verdict(&wrapped, "unsupported").contains(reason));
    }
}

#[test]
fn computation_checks_index_witness_and_minor() {
    let call = through(r#"{"def""#);
    let bare = call.replace(r#""type":52,"value":63"#, r#""type":0,"value":53"#);
    assert_eq!(
        verdict(&bare, "unsupported"),
        "unsupported: indexed recursor\n"
    );
    for (before, after) in [
        (r#""arg":13,"fn":57"#, r#""arg":2,"fn":57"#),
        (r#""arg":47,"fn":58"#, r#""arg":13,"fn":58"#),
        (r#""arg":1,"fn":56"#, r#""arg":2,"fn":56"#),
        (r#""us":[3,1]"#, r#""us":[1,3]"#),
    ] {
        mutate(call, before, after, "invalid");
    }
    let both = through(r#""value":114"#);
    mutate(
        both,
        r#""arg":13,"fn":108"#,
        r#""arg":2,"fn":108"#,
        "invalid",
    );
}

#[test]
fn hidden_data_cannot_authorize_large_elimination() {
    let (prefix, last) = EXPORT.trim_end().rsplit_once('\n').unwrap();
    let mut record: Value = serde_json::from_str(last).unwrap();
    let prefix = format!("{prefix}\n");
    record["inductive"]["types"][0]["isK"] = json!(true);
    verdict(&append(&prefix, &[record.clone()]), "invalid");
    record["inductive"]["types"][0]["isK"] = json!(false);
    record["inductive"]["types"][0]["hasLargeElim"] = json!(true);
    record["inductive"]["recs"][0]["rules"] = json!([{"ctor":34,"nfields":1,"rhs":41}]);
    verdict(&append(&prefix, &[record]), "invalid");
}
