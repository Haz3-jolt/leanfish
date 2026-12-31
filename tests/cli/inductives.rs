use super::{append, binder, verdict};
use serde_json::{Value, json};

const EXPORT: &str = include_str!("../fixtures/inductives.ndjson");

#[test]
fn checked_structure_stream() {
    let input = include_str!("../fixtures/structures.ndjson");
    verdict(input, "");
    for (from, to, expected) in [
        (r#""rhs":55"#, r#""rhs":54"#, "invalid"),
        (r#""us":[1,4]"#, r#""us":[4,1]"#, "invalid"),
        (r#""isUnsafe":false"#, r#""isUnsafe":true"#, "unsupported"),
        (r#""isRec":false"#, r#""isRec":true"#, "unsupported"),
        (r#""rhs":27"#, r#""rhs":1000"#, "malformed"),
        (
            r#""body":66,"name":21"#,
            r#""body":63,"name":21"#,
            "unsupported",
        ),
    ] {
        verdict(&input.replacen(from, to, 1), expected);
    }
    verdict(&format!("{input}{{}}\n"), "malformed");
}

fn group_inputs(export: &str, project: bool) -> Vec<(String, Value)> {
    let mut prefix = String::new();
    let mut groups = Vec::new();
    for line in export.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        if record.get("inductive").is_some() {
            groups.push((prefix.clone(), record));
            continue;
        }
        if project {
            if record.get("il").is_some() {
                continue;
            }
            if record.get("sort").is_some() {
                record["sort"] = json!(0);
            } else if record.get("const").is_some() {
                record = json!({"ie":record["ie"],"bvar":0});
            }
        }
        prefix.push_str(&record.to_string());
        prefix.push('\n');
    }
    groups
}

fn structural_pass(prefix: &str, group: &Value, reason: &str) {
    let input = append(prefix, std::slice::from_ref(group));
    assert_eq!(
        verdict(&input, "unsupported"),
        format!("unsupported: {reason}\n")
    );
}

#[test]
fn lean_inductive_differentials() {
    verdict(EXPORT, "");
    let groups = group_inputs(EXPORT, false);
    assert_eq!(groups.len(), 3);
    for (prefix, group) in &groups {
        verdict(&append(prefix, std::slice::from_ref(group)), "");
    }
    let (prefix, projected) = &group_inputs(EXPORT, true)[1];
    structural_pass(prefix, projected, "inductive semantics");

    let (prefix, hollow) = &groups[0];
    let mut duplicate = hollow.clone();
    duplicate["inductive"]["types"][0]["levelParams"] = json!([3, 3]);
    assert!(verdict(&append(prefix, &[duplicate]), "invalid").contains("level parameter"));
    let mut short = hollow.clone();
    short["inductive"]["types"][0]["numParams"] = json!(2);
    short["inductive"]["types"][0]["type"] = json!(10);
    short["inductive"]["recs"] = json!([]);
    let short_input = append(
        prefix,
        &[json!({"ie":9,"sort":0}), binder(10, "forallE", 9, 9), short],
    );
    assert!(verdict(&short_input, "invalid").contains("arity"));
}

#[test]
fn recursive_sprout_requires_semantic_validation() {
    let (prefix, sprout) = &group_inputs(EXPORT, false)[1];
    verdict(&append(prefix, std::slice::from_ref(sprout)), "");
    let mut negative = sprout.clone();
    negative["inductive"]["ctors"][1]["type"] = json!(61);
    negative["inductive"]["types"][0]["isRec"] = json!(false);
    let input = append(
        prefix,
        &[
            binder(60, "forallE", 16, 12),
            binder(61, "forallE", 9, 60),
            negative,
        ],
    );
    verdict(&input, "unsupported");
    let (projected, negative) = &group_inputs(&input, true)[0];
    structural_pass(projected, negative, "group size");
}

#[test]
fn inductive_relationships() {
    let (prefix, sprout) = &group_inputs(EXPORT, true)[1];
    for (path, replacement) in [
        ("/types", json!([])),
        ("/types/0/name", json!(0)),
        ("/types/0/all", json!([6, 6])),
        ("/types/0/all", json!([1])),
        ("/types/0/ctors", json!([8, 8])),
        ("/types/0/ctors", json!([8])),
        ("/types/0/hasEta", json!("true")),
        ("/types/0/hasProjections", Value::Null),
        ("/ctors", json!([])),
        ("/ctors/0/name", json!(6)),
        ("/ctors/0/induct", json!(1)),
        ("/ctors/1/cidx", json!(0)),
        ("/ctors/1/numParams", json!(0)),
        ("/ctors/1/levelParams", json!([7])),
        ("/ctors/0/numFields", json!(u32::MAX)),
        ("/recs", json!([])),
        ("/recs/0/name", json!(2)),
        ("/recs/0/all", json!([8])),
        ("/recs/0/levelParams", json!([3, 13])),
        ("/recs/0/numParams", json!(2)),
        ("/recs/0/numMotives", json!(2)),
        ("/recs/0/numMinors", json!(1)),
        ("/recs/0/numIndices", json!(1)),
        ("/recs/0/rules", json!([])),
        ("/recs/0/rules/0/ctor", json!(6)),
        ("/recs/0/rules/1/ctor", json!(8)),
        ("/recs/0/rules/0/nfields", json!(0)),
        ("/recs/0/rules/0/rhs", json!(60)),
    ] {
        let mut bad = sprout.clone();
        *bad["inductive"].pointer_mut(path).unwrap() = replacement;
        verdict(&append(prefix, &[bad]), "malformed");
    }

    let mut missing = sprout.clone();
    missing["inductive"]["types"][0]
        .as_object_mut()
        .unwrap()
        .remove("hasEta");
    verdict(&append(prefix, &[missing]), "malformed");

    let aliases = append(
        prefix,
        &[
            json!({"in":17,"str":{"pre":0,"str":"Sprout"}}),
            json!({"in":18,"str":{"pre":0,"str":"u"}}),
        ],
    );
    let mut aliased = sprout.clone();
    aliased["inductive"]["ctors"][0]["induct"] = json!(17);
    structural_pass(&aliases, &aliased, "inductive semantics");
    aliased["inductive"]["types"][0]["levelParams"] = json!([3, 18]);
    verdict(&append(&aliases, &[aliased]), "invalid");

    for (path, value) in [
        ("/types/0/numIndices", u32::MAX),
        ("/ctors/0/type", 0),
        ("/recs/0/type", 0),
    ] {
        let mut bad = sprout.clone();
        *bad["inductive"].pointer_mut(path).unwrap() = json!(value);
        assert!(verdict(&append(prefix, &[bad]), "invalid").contains("arity"));
    }

    let mut reducible = sprout.clone();
    reducible["inductive"]["ctors"][0]["type"] = json!(60);
    let alias = json!({"ie":60,"letE":{"name":0,"type":0,"value":0,"body":12,"nondep":false}});
    assert!(
        verdict(&append(prefix, &[alias, reducible.clone()]), "unsupported").contains("reduction")
    );
    reducible["inductive"]["ctors"][0]["type"] = json!(12);
    assert!(verdict(&append(prefix, &[reducible.clone()]), "unsupported").contains("reduction"));
    reducible["inductive"]["recs"][0]["rules"][0]["rhs"] = json!(60);
    verdict(&append(prefix, &[reducible]), "malformed");

    let mut nested = sprout.clone();
    nested["inductive"]["types"][0]["numNested"] = json!(1);
    nested["inductive"]["recs"][0]["rules"][0]["ctor"] = json!(1);
    assert!(verdict(&append(prefix, &[nested.clone()]), "unsupported").contains("nested"));
    nested["inductive"]["recs"][0]["rules"][0]["rhs"] = json!(60);
    verdict(&append(prefix, &[nested]), "malformed");
}

#[test]
fn mutual_ownership_is_independent_of_recursor_order() {
    let (prefix, truce) = &group_inputs(EXPORT, true)[2];
    let prefix = append(prefix, &[binder(71, "forallE", 0, 70)]);
    let mut pair = truce.clone();
    let group = &mut pair["inductive"];
    group["types"] = json!(vec![group["types"][0].clone(); 2]);
    group["recs"] = json!(vec![group["recs"][0].clone(); 2]);
    for (index, name, rec_name, ctor) in [(0usize, 17, 20, 18), (1, 1, 2, 19)] {
        let ty = &mut group["types"][index];
        ty["name"] = json!(name);
        ty["all"] = json!([17, 1]);
        ty["ctors"] = json!([ctor]);
        group["ctors"][index]["induct"] = json!(name);
        group["ctors"][index]["cidx"] = json!(0);
        let rec = &mut group["recs"][1 - index];
        rec["name"] = json!(rec_name);
        rec["all"] = json!([17, 1]);
        rec["type"] = json!(71);
        rec["numMotives"] = json!(2);
        rec["rules"] = json!([{"ctor":ctor,"rhs":0,"nfields":0}]);
    }
    structural_pass(&prefix, &pair, "group size");
    for (path, value) in [
        ("/types/1/all", json!([1])),
        ("/types/1/name", json!(17)),
        ("/types/1/levelParams", json!([3])),
        ("/ctors/1/induct", json!(17)),
        ("/recs/0/rules/0/ctor", json!(18)),
    ] {
        let mut bad = pair.clone();
        *bad["inductive"].pointer_mut(path).unwrap() = value;
        verdict(&append(&prefix, &[bad]), "malformed");
    }
}
