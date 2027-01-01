use super::{app, append, binder, compare, lets::binding, verdict};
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
            "invalid",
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

#[test]
fn let_parameter_copies() {
    let (prefix, mut record) = group_inputs(include_str!("../fixtures/nbox.ndjson"), false)
        .pop()
        .unwrap();
    let prefix = append(
        &prefix,
        &[
            json!({"il":3,"succ":1}),
            json!({"ie":28,"sort":3}),
            binding(29, 28, 0, 2),
            binder(30, "forallE", 29, 0),
            binder(31, "forallE", 29, 6),
            binder(32, "forallE", 29, 21),
            binder(33, "lam", 29, 26),
        ],
    );
    let group = &mut record["inductive"];
    group["types"][0]["type"] = json!(30);
    group["ctors"][0]["type"] = json!(31);
    group["recs"][0]["type"] = json!(32);
    group["recs"][0]["rules"][0]["rhs"] = json!(33);
    compare(&append(&prefix, std::slice::from_ref(&record)), "", 0);
    let unused = append(&prefix, &[binding(34, 28, 0, 2), record.clone()]);
    assert_eq!(
        verdict(&unused, "unsupported"),
        "unsupported: unchecked let\n"
    );
    for (kind, body) in [("forallE", 21), ("lam", 26)] {
        let mut copy = record.clone();
        let rec = &mut copy["inductive"]["recs"][0];
        if kind == "lam" {
            rec["rules"][0]["rhs"] = json!(35);
        } else {
            rec["type"] = json!(35);
        }
        for (result, category, exit) in [(2, "", 0), (0, "invalid", 1)] {
            let nodes = [
                binding(34, 28, 0, result),
                binder(35, kind, 34, body),
                copy.clone(),
            ];
            compare(&append(&prefix, &nodes), category, exit);
        }
    }
}

#[test]
fn let_field_relocation() {
    let (prefix, mut record) = group_inputs(include_str!("../fixtures/nbox.ndjson"), false)
        .pop()
        .unwrap();
    let group = &mut record["inductive"];
    group["ctors"][0]["type"] = json!(30);
    group["recs"][0]["type"] = json!(35);
    group["recs"][0]["rules"][0]["rhs"] = json!(41);
    for (value, body, category, exit) in [
        (12, 36, "", 0),
        (4, 36, "invalid", 1),
        (12, 2, "invalid", 1),
    ] {
        let input = append(
            &prefix,
            &[
                binding(28, 0, 2, 4),
                binder(29, "forallE", 28, 5),
                binder(30, "forallE", 0, 29),
                binding(31, 0, 4, 12),
                binder(32, "forallE", 31, 15),
                binder(33, "forallE", 32, 19),
                binder(34, "forallE", 10, 33),
                binder(35, "forallE", 0, 34),
                json!({"ie":36,"bvar":3}),
                binding(37, 0, value, body),
                binder(38, "lam", 37, 23),
                binder(39, "lam", 32, 38),
                binder(40, "lam", 10, 39),
                binder(41, "lam", 0, 40),
                record.clone(),
            ],
        );
        compare(&input, category, exit);
    }
}

#[test]
fn flat_enumeration_lambdas() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    let suffix = include_str!("../fixtures/enumeration-application.ndjson");
    let (body, declaration) = suffix.trim_end().rsplit_once('\n').unwrap();
    for count in [100, 128, 30_000, 34_000, 50_000, 100_001] {
        let mut records = Vec::new();
        let mut declaration: Value = serde_json::from_str(declaration).unwrap();
        let (mut ty, mut value) = (39, 36);
        for index in 0..count {
            let next = 40 + index * 2;
            records.push(binder(next, "forallE", 22, ty));
            records.push(binder(next + 1, "lam", 22, value));
            (ty, value) = (next, next + 1);
        }
        declaration["def"]["type"] = json!(ty);
        declaration["def"]["value"] = json!(value);
        records.push(declaration);
        let input = append(&format!("{switch}{body}\n"), &records);
        compare(&input, "", 0);
        let invalid = input.replace(r#""fn":29,"arg":6"#, r#""fn":29,"arg":5"#);
        compare(&invalid, "invalid", 1);
        let wrong = input.replace(r#""fn":32,"arg":5"#, r#""fn":32,"arg":6"#);
        compare(&wrong, "invalid", 1);
    }
}

#[test]
fn nested_enumeration_arguments() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    let suffix = include_str!("../fixtures/enumeration-application.ndjson");
    let (body, declaration) = suffix.trim_end().rsplit_once('\n').unwrap();
    for count in [100, 128, 1024, 25_000, 35_000] {
        let mut declaration: Value = serde_json::from_str(declaration).unwrap();
        let mut records = vec![binder(40, "lam", 6, 5)];
        let mut value = 33;
        for index in 41..41 + count {
            records.push(app(index, 40, value));
            value = index;
        }
        for domain in [5, 22, 22] {
            records.push(binder(value + 1, "lam", domain, value));
            value += 1;
        }
        declaration["def"]["value"] = json!(value);
        records.push(declaration);
        let input = append(&format!("{switch}{body}\n"), &records);
        compare(&input, "", 0);
        let invalid = input.replace(r#""fn":29,"arg":6"#, r#""fn":29,"arg":5"#);
        compare(&invalid, "invalid", 1);
        let wrong = input.replace(r#""fn":32,"arg":5"#, r#""fn":32,"arg":6"#);
        compare(&wrong, "invalid", 1);
    }
}

#[test]
fn alternating_enumeration_binders() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    let suffix = include_str!("../fixtures/enumeration-application.ndjson");
    let (body, declaration) = suffix.trim_end().rsplit_once('\n').unwrap();
    for count in [60, 65, 128, 256] {
        let mut declaration: Value = serde_json::from_str(declaration).unwrap();
        let mut records = Vec::new();
        let mut value = 5;
        let mut next = 40;
        for depth in (1..=count).rev() {
            records.push(json!({"ie":next,"bvar":depth}));
            records.push(binder(next + 1, "lam", next, value));
            records.push(app(next + 2, next + 1, if depth == 1 { 33 } else { 5 }));
            value = next + 2;
            next += 3;
        }
        for domain in [5, 22, 22] {
            records.push(binder(value + 1, "lam", domain, value));
            value += 1;
        }
        declaration["def"]["value"] = json!(value);
        records.push(declaration);
        let input = append(&format!("{switch}{body}\n"), &records);
        compare(&input, "", 0);
        let invalid = input.replace(r#""fn":29,"arg":6"#, r#""fn":29,"arg":5"#);
        compare(&invalid, "invalid", 1);
        let wrong = input.replace(r#""fn":32,"arg":5"#, r#""fn":32,"arg":6"#);
        compare(&wrong, "invalid", 1);
        let prefix = format!("{switch}{body}\n");
        records[1]["lam"]["type"] = json!(3);
        assert!(verdict(&append(&prefix, &records), "invalid").contains("expected a type"));
        records[1]["lam"]["type"] = json!(40);
        records[1]["lam"]["body"] = json!(23);
        for levels in [json!([]), json!([1, 1])] {
            let prefix = prefix.replace(
                r#""name":4,"us":[1]"#,
                &format!(r#""name":4,"us":{levels}"#),
            );
            assert!(
                verdict(&append(&prefix, &records), "invalid").contains("universe arity mismatch")
            );
        }
    }
}

#[test]
fn repeated_enumeration_judgments() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    let suffix = include_str!("../fixtures/enumeration-application.ndjson");
    let (body, declaration) = suffix.trim_end().rsplit_once('\n').unwrap();
    for fresh in [false, true] {
        for invalid in [false, true] {
            let mut declaration: Value = serde_json::from_str(declaration).unwrap();
            // Under P, Q, q : Q, build (fun (_ : Q) (x : Q) => x) pickOn.
            let mut records = vec![binder(40, "lam", 24, 5), binder(41, "lam", 6, 40)];
            let mut next = 42;
            let mut value = 5;
            for i in 0..1000 {
                // The outermost function argument is visited first.
                let bad = invalid && i == 0;
                let pick = if fresh || bad {
                    records.push(binder(next, "lam", 1, 22));
                    records.push(app(next + 1, 23, next));
                    records.push(app(next + 2, next + 1, 24));
                    records.push(app(next + 3, next + 2, if bad { 5 } else { 6 }));
                    records.push(app(next + 4, next + 3, 3));
                    records.push(app(next + 5, 26, next + 4));
                    records.push(app(next + 6, next + 5, 5));
                    next += 7;
                    next - 1
                } else {
                    33
                };
                records.push(app(next, 41, pick));
                records.push(app(next + 1, next, value));
                value = next + 1;
                next += 2;
            }
            for domain in [5, 22, 22] {
                records.push(binder(next, "lam", domain, value));
                value = next;
                next += 1;
            }
            declaration["def"]["value"] = json!(value);
            records.push(declaration);
            let input = append(&format!("{switch}{body}\n"), &records);
            verdict(&input, if invalid { "invalid" } else { "" });
        }
    }
}

#[test]
fn wide_enumeration_telescopes() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    for count in [124, 125, 128, 180] {
        let (prefix, mut record) = group_inputs(switch, false).pop().unwrap();
        let group = &mut record["inductive"];
        let mut records = Vec::new();
        let mut domains = vec![11];
        let mut variables = Vec::new();
        let mut constructors = Vec::new();
        let mut next = 22;
        let first_constructor = next + 1;
        for tag in 0..count {
            let name = 6 + tag;
            records.push(json!({"in":name,"str":{"pre":1,"str":format!("case{tag}")}}));
            let mut ctor = group["ctors"][0].clone();
            ctor["name"] = json!(name);
            ctor["cidx"] = json!(tag);
            constructors.push(ctor);
            records.push(json!({"ie":next,"bvar":tag}));
            variables.push(next);
            records.push(json!({"ie":next+1,"const":{"name":name,"us":[]}}));
            records.push(app(next + 2, next, next + 1));
            domains.push(next + 2);
            next += 3;
        }
        group["types"][0]["ctors"] = json!((6..6 + count).collect::<Vec<_>>());
        group["ctors"] = Value::Array(constructors);
        records.push(json!({"ie":next,"bvar":count+1}));
        records.push(app(next + 1, next, variables[0]));
        records.push(binder(next + 2, "forallE", 1, next + 1));
        let major = next + 2;
        next += 3;
        let mut telescope = |kind, mut body| {
            for &domain in domains.iter().rev() {
                records.push(binder(next, kind, domain, body));
                body = next;
                next += 1;
            }
            body
        };
        let rec = &mut group["recs"][0];
        rec["type"] = json!(telescope("forallE", major));
        rec["numMinors"] = json!(count);
        let mut rules = Vec::new();
        for (tag, &variable) in variables.iter().rev().enumerate() {
            let rhs = telescope("lam", variable);
            rules.push(json!({"ctor":6+tag,"nfields":0,"rhs":rhs}));
        }
        rec["rules"] = Value::Array(rules);
        let input = append(&prefix, &records);
        let declared = append(&input, std::slice::from_ref(&record));
        verdict(&declared, "");
        let name = 6 + count;
        let prop = next;
        let mut applied = vec![
            json!({"in":name,"str":{"pre":0,"str":"select"}}),
            json!({"ie":prop,"sort":0}),
            json!({"ie":next+1,"const":{"name":4,"us":[0]}}),
            binder(next + 2, "lam", 1, variables[2]),
            app(next + 3, next + 1, next + 2),
        ];
        next += 4;
        for _ in 0..count {
            applied.push(app(next, next - 1, 5));
            next += 1;
        }
        let last_minor = applied.len() - 1;
        applied.extend([
            app(next, next - 1, first_constructor),
            binder(next + 1, "lam", 5, next),
            binder(next + 2, "lam", prop, next + 1),
            binder(next + 3, "forallE", 5, 6),
            binder(next + 4, "forallE", prop, next + 3),
            json!({"def":{"name":name,"all":[name],"hints":{"regular":1},"levelParams":[],
                          "safety":"safe","type":next+4,"value":next+2}}),
        ]);
        compare(&append(&declared, &applied), "", 0);
        applied[last_minor]["app"]["arg"] = json!(6);
        compare(&append(&declared, &applied), "invalid", 1);
        let rules = &mut record["inductive"]["recs"][0]["rules"];
        rules[count - 1]["rhs"] = rules[0]["rhs"].clone();
        assert!(
            verdict(&append(&input, &[record]), "invalid").contains("inductive eliminator or rule")
        );
    }
}

fn invalid_group(prefix: &str, group: &Value, reason: &str) {
    let input = append(prefix, std::slice::from_ref(group));
    assert_eq!(verdict(&input, "invalid"), format!("invalid: {reason}\n"));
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
    invalid_group(prefix, projected, "expected inductive family");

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
    assert!(verdict(&input, "invalid").contains("negative recursive occurrence"));
    let (projected, negative) = &group_inputs(&input, true)[0];
    invalid_group(projected, negative, "expected inductive family");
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
    invalid_group(&aliases, &aliased, "expected inductive family");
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
    invalid_group(&prefix, &pair, "incorrect computation rule count");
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

#[test]
fn repeated_open_branches() {
    let switch = include_str!("../fixtures/enumeration.ndjson");
    let suffix = include_str!("../fixtures/enumeration-application.ndjson");
    let (body, _) = suffix.trim_end().rsplit_once('\n').unwrap();
    for varying in [false, true] {
        for invalid in [false, true] {
            // Choose Q under P..., Q, q:Q. Either change the first (unselected)
            // branch or re-enter the same open lambda in every argument.
            let mut r = vec![binder(40, "lam", 24, 5), binder(41, "lam", 6, 40)];
            let mut value = 5;
            let mut next = 42;
            let mut shared = None;
            for i in 0..1500 {
                let bad = invalid && i == 0;
                let pick = if !varying && let Some(pick) = shared {
                    pick
                } else {
                    let index = if bad {
                        u32::from(!varying)
                    } else if varying {
                        i + 2
                    } else {
                        3
                    };
                    r.push(json!({"ie":next,"bvar":index}));
                    r.push(app(next + 1, 28, next));
                    r.push(app(next + 2, next + 1, if varying { 6 } else { 24 }));
                    r.push(app(next + 3, next + 2, 3));
                    r.push(app(next + 4, 26, next + 3));
                    r.push(app(next + 5, next + 4, if varying { 5 } else { 6 }));
                    next += 6;
                    if !varying {
                        r.push(binder(next, "lam", 22, next - 1));
                        r.push(app(next + 1, next, 6));
                        next += 2;
                        if !bad {
                            shared = Some(next - 1);
                        }
                    }
                    next - 1
                };
                r.push(app(next, 41, pick));
                r.push(app(next + 1, next, value));
                value = next + 1;
                next += 2;
            }
            r.push(binder(next, "lam", 5, value));
            value = next;
            next += 1;
            let mut ty = 37;
            for _ in 0..if varying { 1501 } else { 2 } {
                r.push(binder(next, "lam", 22, value));
                r.push(binder(next + 1, "forallE", 22, ty));
                value = next;
                ty = next + 1;
                next += 2;
            }
            r.push(super::definitions::definition(6, ty, value));
            verdict(
                &append(&format!("{switch}{body}\n"), &r),
                if invalid { "invalid" } else { "" },
            );
        }
    }
}

#[test]
fn iterative_structure_arguments() {
    // fun (A : Type) (x : A) => NBox.rec A (fun _ => A) (fun y => y) (NBox.mk A x)
    for (minor, shared, count) in [(false, false, 65), (true, false, 65), (false, true, 20000)] {
        for bad in [false, true] {
            let mut r = vec![
                json!({"in":10,"str":{"pre":0,"str":"unpack"}}),
                binder(28, "forallE", 2, 4),
                binder(29, "forallE", 0, 28),
                binder(30, "lam", 5, 12),
                json!({"ie":31,"const":{"name":5,"us":[1]}}),
                app(32, 31, 4),
                app(33, 32, 30),
                app(34, 11, 4),
                binder(35, "lam", 4, 2),
            ];
            let mut next = 36;
            let mut value = if bad && shared { 4 } else { 2 };
            for i in (0..count).rev() {
                if shared {
                    r.push(app(next, 35, value));
                    next += 1;
                } else {
                    r.push(json!({"ie":next,"bvar":i+1+u32::from(minor)}));
                    r.push(binder(next + 1, "lam", next, value));
                    r.push(app(
                        next + 2,
                        next + 1,
                        if bad && i == 0 {
                            if minor { 12 } else { 4 }
                        } else {
                            2
                        },
                    ));
                    next += 3;
                }
                value = next - 1;
            }
            r.extend([
                binder(next, "lam", 4, if minor { value } else { 2 }),
                app(next + 1, 34, if minor { 2 } else { value }),
                app(next + 2, 33, next),
                app(next + 3, next + 2, next + 1),
                binder(next + 4, "lam", 2, next + 3),
                binder(next + 5, "lam", 0, next + 4),
                super::definitions::definition(10, 29, next + 5),
            ]);
            verdict(
                &append(include_str!("../fixtures/nbox.ndjson"), &r),
                if bad { "invalid" } else { "" },
            );
        }
    }
}
