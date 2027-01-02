use super::*;
use CheckError::{Invalid, Malformed, Unsupported};
use serde_json::{Value, json};
use term::NameId;

const BOX: &str = include_str!("../tests/fixtures/nbox.ndjson");
const MAGMA: &str = include_str!("../tests/fixtures/magma.ndjson");
const STRUCTURES: &str = include_str!("../tests/fixtures/structures.ndjson");

fn measure<R: BufRead>(input: R) -> (Result<(), CheckError>, export::Decoder<R>, Declarations) {
    let mut decoder = export::Decoder::new(input);
    let mut declarations = Declarations::new();
    let result = check_records(
        &mut decoder,
        &mut kernel::PrefixCache::default(),
        &mut declarations,
    );
    (result, decoder, declarations)
}

fn run(input: &str) -> (Result<(), CheckError>, usize, Declarations) {
    let (result, decoder, declarations) = measure(input.as_bytes());
    (result, decoder.decoded, declarations)
}

#[test]
#[ignore = "requires pinned exports from scripts/check-structures.sh"]
fn large_structure_rollback() {
    let directory = std::path::PathBuf::from(std::env::var_os("STRUCTURE_EXPORTS").unwrap());
    let rollback = |file: &str, reason| {
        let input = std::fs::read_to_string(directory.join(file)).unwrap();
        let (prefix, _) = input.trim_end().rsplit_once('\n').unwrap();
        let (result, decoder, declarations) = measure(input.as_bytes());
        assert_eq!(result, Err(Invalid(reason)), "{file}");
        assert_eq!(decoder.published_groups, 0);
        assert_eq!(declarations, run(prefix).2);
    };
    let mut successors = Vec::new();
    for prefix in ["", "Pi"] {
        for join in ["", "Max", "Imax"] {
            for variant in ["Shared", "180", "Relevant", "Both"] {
                successors.push(format!("Successors{prefix}{join}{variant}"));
            }
        }
    }
    for (family, count) in [
        ("Annotated25000", 4),
        ("FreshAnnotated25000", 4),
        ("UnusedAnnotated14286", 4),
        ("WideAnnotated4096", 4),
        ("WideAnnotated31250", 4),
        ("AnnotatedMax22x128", 4),
        ("AnnotatedMax96x128", 4),
        ("AnnotatedMax96x5600", 4),
        ("AnnotatedMax96x6200", 4),
        ("AnnotatedMax22x26000", 4),
        ("DistinctLevels", 4),
        ("SharedBody950", 4003),
        ("SharedBody1000", 4003),
        ("SharedBodyPrefixes2800", 2803),
        ("SharedBodyPrefixes2900", 2903),
        ("Successors160", 4),
        ("SuccessorsMax20Slots", 4),
        ("SuccessorsMax22Slots", 4),
        ("SuccessorsApplied1x380", 4),
        ("SuccessorsApplied64x380", 4),
        ("SuccessorsApplied128x360", 4),
        ("SuccessorsApplied128x380", 4),
        ("AliasMaximum5", 4),
        ("AliasMaximum800", 4),
        ("DistinctAliasMaximum4", 4),
        ("DistinctAliasMaximum5", 4),
        ("EqualAliasMaximum", 4),
        ("SuccessorAliasMaximum", 4),
        ("PiEqualAliasMaximum", 4),
        ("PiSuccessorAliasMaximum", 4),
        ("RepeatedAliasMaximum", 4),
        ("PiRepeatedAliasMaximum", 4),
        ("DisjointAliasMaximum48", 4),
        ("PiDisjointAliasMaximum48", 4),
        ("DisjointAliasMaximum54", 4),
        ("PiDisjointAliasMaximum54", 4),
        ("Maximum96", 3),
        ("DistinctMaximum96", 3),
        ("Wide225000", 3),
        ("Wide250000", 3),
        ("Separate4096", 3),
        ("WideSeparate225000", 3),
        ("DistinctAnnotated14286", 4),
        ("DistinctAnnotated100000", 4),
        ("Distinct100000", 3),
        ("Fresh50000", 3),
    ]
    .into_iter()
    .chain(successors.iter().map(|family| (family.as_str(), 4)))
    {
        let alias = family == "DistinctLevels"
            || family.starts_with("SharedBody")
            || family.contains("AliasMaximum")
            || family.starts_with("Successors");
        let file = format!("{family}-valid.ndjson");
        let input = std::fs::read_to_string(directory.join(&file)).unwrap();
        let (result, decoder, declarations) = measure(input.as_bytes());
        assert_eq!(result, Ok(()), "{file}");
        assert_eq!(decoder.published_groups, 1);
        assert_eq!(declarations.len(), count);
        rollback(
            &format!("{family}-forged.ndjson"),
            "inductive eliminator or rule",
        );
        if matches!(family, "Separate4096" | "WideSeparate225000") {
            for prefix in ["rec", "rule"] {
                rollback(
                    &format!("{family}-{prefix}-domain.ndjson"),
                    "inductive eliminator or rule",
                );
            }
        } else if alias {
            rollback(
                &format!("{family}-level.ndjson"),
                "constructor field universe",
            );
        } else if !matches!(family, "Maximum96" | "Wide225000" | "Wide250000") {
            rollback(&format!("{family}-domain.ndjson"), "product type mismatch");
        }
        if matches!(
            family,
            "UnusedAnnotated14286" | "WideAnnotated4096" | "WideAnnotated31250"
        ) || family.starts_with("AnnotatedMax")
        {
            rollback(&format!("{family}-level.ndjson"), "product type mismatch");
        } else if !alias {
            continue;
        }
        for (fault, reason) in [
            ("scope", "unbound universe parameter"),
            ("arity", "universe arity mismatch"),
        ] {
            rollback(&format!("{family}-{fault}.ndjson"), reason);
        }
    }
    for (file, reason) in [
        ("Wide15000-forged.ndjson", "inductive eliminator or rule"),
        ("Wide50000-forged.ndjson", "inductive eliminator or rule"),
        ("Wide100000-forged.ndjson", "inductive eliminator or rule"),
        ("Repeated-forged.ndjson", "inductive eliminator or rule"),
        ("Repeated-level.ndjson", "constructor field universe"),
        ("FreshLevels-forged.ndjson", "inductive eliminator or rule"),
        ("FreshLevels-level.ndjson", "constructor field universe"),
        ("DepIndex-forged.ndjson", "product type mismatch"),
    ] {
        rollback(file, reason);
    }
}

#[test]
#[ignore = "requires pinned exports from scripts/check-structures.sh"]
fn large_enumeration_rollback() {
    let directory = std::path::PathBuf::from(std::env::var_os("STRUCTURE_EXPORTS").unwrap());
    for file in [
        "forged-last.ndjson",
        "forged-slot.ndjson",
        "fresh-last.ndjson",
        "fresh-slot.ndjson",
    ] {
        let input = std::fs::File::open(directory.join(file)).unwrap();
        let (result, decoder, declarations) = measure(std::io::BufReader::new(input));
        assert_eq!(result, Err(Invalid("inductive eliminator or rule")));
        assert_eq!(decoder.published_groups, 0);
        assert!(declarations.is_empty());
    }
}

#[test]
#[ignore = "requires pinned exports from scripts/check-structures.sh"]
fn general_groups() {
    let directory = std::path::PathBuf::from(std::env::var_os("STRUCTURE_EXPORTS").unwrap());
    let input = std::fs::read_to_string(directory.join("groups.ndjson")).unwrap();
    let (result, _, entries) = run(&input);
    result.unwrap();
    let info = |name| entries[&NameId(name)].inductive.as_deref().unwrap();
    assert!(info(1).has_projections && info(1).has_eta);
    assert_eq!(info(1), info(9));
    assert_eq!(info(1).constructors[0].num_fields, 2);
    assert_eq!((info(14).num_indices, info(14).num_minors), (2, 3));
    assert_eq!((info(97).num_indices, info(98).num_indices), (1, 2));
    assert_eq!(info(98), info(110));
    assert_eq!((info(110).num_motives, info(110).num_minors), (2, 3));
    assert_eq!(info(110).constructors[0].rhs.unwrap().index(), 746);
    for (from, to) in [
        (
            r#""body":10,"name":8,"type":5"#,
            r#""body":10,"name":8,"type":9"#,
        ),
        (r#""arg":9,"fn":60"#, r#""arg":21,"fn":60"#),
        (r#""name":44,"us":[6,1]"#, r#""name":54,"us":[6,1]"#),
        (r#""rhs":746"#, r#""rhs":716"#),
        (r#""induct":98"#, r#""induct":97"#),
        (r#""all":[97,98]"#, r#""all":[98,97]"#),
    ] {
        let (prefix, _) = input.split_once(from).unwrap();
        let before = run(&prefix[..prefix.rfind('\n').unwrap()]).2;
        let (result, _, after) = run(&change(&input, from, to));
        assert!(
            matches!(result, Err(Invalid(_) | Malformed(_))),
            "{from}: {result:?}"
        );
        assert_eq!(before, after, "{from}");
    }
    let (prefix, last) = input.trim_end().rsplit_once('\n').unwrap();
    let mut group: Value = serde_json::from_str(last).unwrap();
    for field in ["ctors", "recs"] {
        group["inductive"][field].as_array_mut().unwrap().reverse();
    }
    let (result, _, reordered) = run(&format!("{prefix}\n{group}"));
    result.unwrap();
    assert_eq!(entries, reordered);
}

fn stop_record<R: BufRead>(decoder: &export::Decoder<R>) -> (usize, String, Value) {
    let (position, line) = decoder.current_record();
    let record: serde_json::Map<String, Value> = serde_json::from_str(line).unwrap();
    let (tag, payload) = record
        .into_iter()
        .find(|(key, _)| !matches!(key.as_str(), "ie" | "in" | "il"))
        .unwrap();
    (position, tag, payload)
}

#[test]
fn v31_decline_before_decode() {
    let identity = include_str!("../tests/fixtures/identity31.ndjson");
    let input = format!(r#"{identity}{{"inductive":{{"types":[],"ctors":[],"recs":[]}}}}"#);
    let (result, decoder, declarations) = measure(input.as_bytes());
    assert_eq!(result, Err(Unsupported("3.1.0 record")));
    assert_eq!((decoder.decoded, declarations.len()), (12, 1));
    let (position, tag, _) = stop_record(&decoder);
    assert_eq!((position, tag.as_str()), (13, "inductive"));
}

#[test]
#[ignore = "requires paths to exports on stdin"]
fn frozen_progress() {
    let paths = std::io::stdin()
        .lines()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert!(!paths.is_empty());
    let mut parsed = 0;
    let mut verified = 0;
    let mut groups = 0;
    let mut stops = std::collections::BTreeMap::new();
    for path in &paths {
        let reader = std::io::BufReader::new(std::fs::File::open(path).unwrap());
        let (result, decoder, declarations) = measure(reader);
        parsed += decoder.decoded;
        verified += declarations.len();
        groups += decoder.published_groups;
        if let Err(Unsupported(reason)) = result {
            let (position, tag, _) = stop_record(&decoder);
            *stops.entry(tag.clone()).or_insert(0) += 1;
            println!(
                "{path}: parsed={} verified={} first unsupported {position} {tag}: {reason}",
                decoder.decoded,
                declarations.len()
            );
        } else {
            println!("{path}: {result:?}");
        }
    }
    println!(
        "inputs={} parsed={parsed} verified={verified} groups={groups} stops={stops:?}",
        paths.len()
    );
}

#[test]
fn semantic_frontier() {
    let fixture = include_str!("../tests/fixtures/zero-add-eq.ndjson");
    let mut reader = fixture.as_bytes();
    let mut prefix = String::new();
    let mut published = Declarations::new();
    for record in 1..=81 {
        assert_ne!(reader.read_line(&mut prefix).unwrap(), 0);
        if record == 43 || record == 81 {
            let (result, decoded, declarations) = run(&prefix);
            result.unwrap();
            assert_eq!(decoded, record);
            assert_eq!(declarations.len(), if record == 43 { 3 } else { 6 });
            println!("parsed={decoded} verified={}", declarations.len());
            published = declarations;
        }
    }
    let (result, decoded, declarations) = run(fixture);
    result.unwrap();
    assert_eq!((decoded, declarations.len()), (122, 9));
    assert!(matches!(
        declarations[&NameId(22)].recursor,
        Some(term::Recursor::Indexed(_))
    ));
    let forged = change(fixture, r#""rhs":91"#, r#""rhs":90"#);
    let (result, decoded, declarations) = run(&forged);
    assert!(matches!(result, Err(Invalid(_))));
    assert_eq!(decoded, 122);
    assert_eq!(declarations, published);
}

fn change(input: &str, from: &str, to: &str) -> String {
    let changed = input.replacen(from, to, 1);
    assert_ne!(input, changed, "{from}");
    changed
}

fn mutate(input: &str, expr: Option<u32>, path: &str, replacement: Value) -> String {
    let mut found = false;
    let mut records = String::new();
    for line in input.lines() {
        let mut record: Value = serde_json::from_str(line).unwrap();
        if expr.map_or(record.get("inductive").is_some(), |id| record["ie"] == id) {
            assert!(!found);
            found = true;
            *record.pointer_mut(path).unwrap() = replacement.clone();
        }
        records.push_str(&record.to_string());
        records.push('\n');
    }
    assert!(found);
    records
}

#[test]
#[ignore = "requires pinned exports from scripts/check-structures.sh"]
fn general_structures() {
    let directory = std::path::PathBuf::from(std::env::var_os("STRUCTURE_EXPORTS").unwrap());
    for (family, prior, edits) in [
        (
            "Mixer",
            1,
            [
                (r#""str":"u_1""#, r#""str":"freshTarget""#),
                (r#""us":[7]"#, r#""us":[6]"#),
                (
                    r#""body":13,"name":15,"type":13"#,
                    r#""body":13,"name":15,"type":2"#,
                ),
                (r#""rhs":59"#, r#""rhs":58"#),
            ]
            .as_slice(),
        ),
        (
            "Couplet",
            0,
            &[
                (r#""ie":2,"sort":5"#, r#""ie":2,"sort":3"#),
                (r#""us":[1,2]"#, r#""us":[2,1]"#),
                (r#""arg":16,"fn":35"#, r#""arg":5,"fn":35"#),
            ],
        ),
        (
            "Crate",
            4,
            &[
                (
                    r#""body":57,"name":17,"type":4"#,
                    r#""body":57,"name":17,"type":56"#,
                ),
                (
                    r#""body":65,"name":17,"type":7"#,
                    r#""body":65,"name":17,"type":4"#,
                ),
                (r#""rhs":77"#, r#""rhs":76"#),
            ],
        ),
    ] {
        let input = std::fs::read_to_string(directory.join(format!("{family}.ndjson"))).unwrap();
        let (result, _, members) = run(&input);
        result.unwrap();
        assert_eq!(members.len(), prior + 3);
        let prefix = input.rsplit_once(r#"{"inductive""#).unwrap().0;
        let before = run(prefix).2;
        assert_eq!(before.len(), prior);
        let rec = members
            .values()
            .find(|member| !before.contains_key(&member.name) && member.recursor.is_some())
            .unwrap();
        assert_eq!(rec.recursor, Some(term::Recursor::Direct));
        let info = rec.inductive.as_deref().unwrap();
        assert_eq!(members[&info.family].inductive.as_deref(), Some(info));
        assert_eq!(info.constructors.len(), 1);
        assert!(info.constructors[0].rhs.is_some());
        for &(from, to) in edits {
            let (result, _, after) = run(&change(&input, from, to));
            assert!(result.is_err(), "{family}: {from}");
            assert_eq!(before, after);
        }
        if family == "Mixer" {
            let opaque = change(
                &input,
                r#""def":{"all":[1],"hints":{"regular":1},"levelParams":[2],"name":1,"safety":"safe""#,
                r#""opaque":{"all":[1],"isUnsafe":false,"levelParams":[2],"name":1"#,
            );
            let (result, _, entries) = run(&opaque);
            assert_eq!(result, Err(Unsupported("product requires conversion")));
            assert_eq!(entries.len(), 1);
            assert!(entries[&NameId(1)].body.is_none());
        }
        if family == "Crate" {
            let dependency = input
                .lines()
                .find(|line| line.starts_with(r#"{"inductive""#))
                .unwrap();
            let missing = change(&input, &format!("{dependency}\n"), "");
            let (result, _, entries) = run(&missing);
            assert_eq!(result, Err(Invalid("unknown constant")));
            assert!(entries.is_empty());
            let group = change(
                input.lines().last().unwrap(),
                r#""type":59"#,
                r#""type":81"#,
            );
            let wrong_level = format!(
                r#"{prefix}{{"ie":78,"const":{{"name":1,"us":[0]}}}}
{{"ie":79,"app":{{"fn":78,"arg":3}}}}
{{"ie":80,"forallE":{{"name":17,"binderInfo":"default","type":79,"body":57}}}}
{{"ie":81,"forallE":{{"name":3,"binderInfo":"implicit","type":0,"body":80}}}}
{group}
"#
            );
            let (result, _, entries) = run(&wrong_level);
            assert_eq!(result, Err(Invalid("product type mismatch")));
            assert_eq!(before, entries);
        }
    }
}

#[test]
fn generated_structure_targets() {
    for (input, target) in [(BOX, "u"), (STRUCTURES, "u_1")] {
        run(input).0.unwrap();
        let renamed = change(
            input,
            &format!(r#""str":"{target}""#),
            r#""str":"freshTarget""#,
        );
        let (result, _, entries) = run(&renamed);
        assert!(matches!(result, Err(Invalid(_))), "{result:?}");
        assert!(entries.is_empty());
    }
}

#[test]
fn singleton_publication_is_atomic() {
    let input = include_str!("../tests/fixtures/singletons.ndjson");
    let forged = change(input, r#""str":"u""#, r#""str":"lift""#);
    let (result, decoder, entries) = measure(forged.as_bytes());
    assert!(matches!(result, Err(Invalid(_))));
    assert_eq!(decoder.published_groups, 0);
    assert!(entries.is_empty());
    let (result, decoder, entries) = measure(input.as_bytes());
    result.unwrap();
    assert_eq!(decoder.published_groups, 4);
    assert_eq!(entries.len(), 12);
    for (name, arity) in [(1, 1), (3, 1), (4, 2), (9, 0), (10, 0), (11, 1), (20, 3)] {
        let signature = &entries[&NameId(name)];
        assert_eq!(signature.params.len(), arity);
        assert!(signature.body.is_none());
        assert!(signature.recursor.is_none());
    }
    for (family, ctor, rec) in [(1, 3, 4), (9, 10, 11), (13, 14, 15), (17, 19, 20)] {
        let info = entries[&NameId(family)].inductive.as_deref().unwrap();
        assert_eq!(entries[&NameId(rec)].inductive.as_deref(), Some(info));
        assert_eq!(info.family, NameId(family));
        assert!(entries[&NameId(ctor)].inductive.is_none());
        assert_eq!(info.constructors.len(), 1);
        assert_eq!(info.constructors[0].name, NameId(ctor));
        assert_eq!(info.constructors[0].num_fields, 0);
        assert!(info.constructors[0].rhs.is_some());
    }
    let (prefix, _) = input.rsplit_once(r#"{"inductive""#).unwrap();
    let (result, _, before) = run(prefix);
    result.unwrap();
    assert_eq!(before.len(), 9);
    for (from, to) in [
        (r#""rhs":43"#, r#""rhs":42"#),
        (r#""type":41"#, r#""type":31"#),
        (r#""type":35}"#, r#""type":25}"#),
        (r#""name":19,"us":[1,4]"#, r#""name":19,"us":[4,1]"#),
    ] {
        let (result, _, after) = run(&change(input, from, to));
        assert!(matches!(result, Err(Invalid(_))), "{result:?}");
        assert_eq!(after, before);
    }
}

#[test]
fn checked_members_and_downstream_definition() {
    let (result, records, entries) = run(BOX);
    result.unwrap();
    assert_eq!((records, entries.len()), (41, 3));
    for (name, arity) in [(1, 0), (3, 0), (5, 1)] {
        assert_eq!(entries[&NameId(name)].params.len(), arity);
    }
    let (result, records, entries) = run(STRUCTURES);
    result.unwrap();
    assert_eq!((records, entries.len()), (138, 8));
    assert_eq!(entries[&NameId(20)].params, [NameId(2)]);
    assert_eq!(entries[&NameId(30)].params, [NameId(2), NameId(31)]);
    for (name, arity) in [(6, 0), (19, 2)] {
        let Some(term::Recursor::Structure(descriptor)) = &entries[&NameId(name)].recursor else {
            panic!("expected structure recursor for {name}");
        };
        assert_eq!(descriptor.field_arity, arity);
    }
    let renamed = STRUCTURES
        .replace("Parcel", "Container")
        .replace("unpack", "openIt");
    run(&renamed).0.unwrap();
    assert!(matches!(
        run(&format!("{STRUCTURES}{{}}\n")).0,
        Err(Malformed(_))
    ));
}

#[test]
fn opaque_structure_elimination_checks_before_publication() {
    let input = change(
        STRUCTURES,
        r#""def":{"all":[30],"hints":{"regular":1},"levelParams":[2,31],"name":30,"safety":"safe""#,
        r#""opaque":{"all":[30],"isUnsafe":false,"levelParams":[2,31],"name":30"#,
    );
    let (result, _, entries) = run(&input);
    result.unwrap();
    assert!(entries[&NameId(20)].body.is_some());
    assert!(entries[&NameId(30)].body.is_none());
    assert!(entries[&NameId(30)].inductive.is_none());
    assert!(entries[&NameId(30)].recursor.is_none());
    let (result, _, entries) = run(&mutate(&input, Some(84), "/app/arg", json!(2)));
    assert_eq!(result, Err(Invalid("product type mismatch")));
    assert!(!entries.contains_key(&NameId(30)));
}

#[test]
fn structure_rules_do_not_skip_let_bindings() {
    let field = change(
        BOX,
        r#"{"inductive"#,
        r#"{"ie":28,"letE":{"name":0,"type":0,"value":2,"body":2,"nondep":false}}
{"ie":29,"forallE":{"binderInfo":"default","body":5,"name":4,"type":28}}
{"ie":30,"forallE":{"binderInfo":"implicit","body":29,"name":2,"type":0}}
{"inductive"#,
    );
    let (result, _, entries) = run(&mutate(&field, None, "/inductive/ctors/0/type", json!(30)));
    assert_eq!(result, Err(Invalid("inductive eliminator or rule")));
    assert!(entries.is_empty());

    let rule = json!({"ie":27,"letE":{"name":0,"type":0,"value":0,"body":26,"nondep":false}});
    let (result, _, entries) = run(&mutate(BOX, Some(27), "", rule));
    assert_eq!(result, Err(Invalid("inductive eliminator or rule")));
    assert!(entries.is_empty());

    let (prefix, _) = STRUCTURES.split_once(r#"{"ie":67,"lam""#).unwrap();
    let shifted = format!(
        r#"{prefix}{{"ie":67,"letE":{{"name":0,"type":4,"value":2,"body":66,"nondep":false}}}}
{{"ie":68,"lam":{{"binderInfo":"default","body":67,"name":21,"type":2}}}}
{{"ie":69,"lam":{{"binderInfo":"default","body":68,"name":3,"type":0}}}}
{{"def":{{"all":[20],"hints":{{"regular":1}},"levelParams":[2],"name":20,"safety":"safe","type":57,"value":69}}}}"#
    );
    let (result, _, entries) = run(&shifted);
    assert_eq!(result, Err(Invalid("product type mismatch")));
    assert_eq!(entries.len(), 6);
}

#[test]
fn failed_projection_preserves_the_checked_prefix() {
    let input = include_str!("../tests/fixtures/prod-snd.ndjson");
    let (prefix, _) = input.split_once(r#"{"in":16,"#).unwrap();
    let (result, _, before) = run(prefix);
    result.unwrap();
    assert_eq!(before[&NameId(1)].inductive, before[&NameId(9)].inductive);
    assert!(before[&NameId(14)].body.is_some());
    for (path, replacement, error) in [
        (
            "/proj/typeName",
            9,
            Invalid("projection receiver type mismatch"),
        ),
        (
            "/proj/typeName",
            7,
            Unsupported("no verified projection descriptor"),
        ),
        ("/proj/idx", 2, Invalid("projection index out of range")),
        ("/proj/idx", 0, Invalid("product type mismatch")),
    ] {
        let forged = mutate(input, Some(53), path, json!(replacement));
        let (result, _, after) = run(&forged);
        assert_eq!(result, Err(error));
        assert_eq!(after, before);
    }
}

#[test]
fn invalid_downstream_terms_do_not_publish() {
    for (from, to) in [
        (r#""us":[1,4]"#, r#""us":[4,1]"#),
        (r#""us":[1,4]"#, r#""us":[4,4]"#),
        (r#""body":4,"name":38"#, r#""body":2,"name":38"#),
        (r#""arg":4,"fn":83"#, r#""arg":2,"fn":83"#),
    ] {
        let (result, records, entries) = run(&change(STRUCTURES, from, to));
        assert_eq!(result, Err(Invalid("product type mismatch")), "{to}");
        assert_eq!((records, entries.len()), (138, 7));
        assert!(!entries.contains_key(&NameId(30)));
    }
    for (from, to) in [
        (r#""name":6,"us":[2,1]"#, r#""name":20,"us":[2,1]"#),
        (r#""name":6,"us":[2,1]"#, r#""name":19,"us":[2,1]"#),
        (r#""us":[2,1]"#, r#""us":[1]"#),
        (r#""us":[2,1]"#, r#""us":[1,1]"#),
        (r#""us":[2,1]"#, r#""us":[2,3]"#),
        (r#""arg":4,"fn":58"#, r#""arg":2,"fn":58"#),
        (r#""body":12,"name":28"#, r#""body":2,"name":28"#),
        (r#""name":28,"type":5"#, r#""name":28,"type":31"#),
        (r#""body":2,"name":29"#, r#""body":12,"name":29"#),
        (r#""name":29,"type":4"#, r#""name":29,"type":0"#),
        (r#""arg":4,"fn":11"#, r#""arg":4,"fn":39"#),
        (r#""arg":2,"fn":64"#, r#""arg":4,"fn":64"#),
        (r#""arg":65,"fn":63"#, r#""arg":2,"fn":63"#),
        (r#""type":57,"value":68"#, r#""type":1,"value":68"#),
    ] {
        let (result, records, entries) = run(&change(STRUCTURES, from, to));
        assert!(result.is_err(), "{from}");
        assert_eq!((records, entries.len()), (105, 6), "{from}");
        assert!(!entries.contains_key(&NameId(20)));
    }
}

#[test]
fn family_reference_requires_a_published_group() {
    let (prefix, group) = BOX.split_once(r#"{"inductive""#).unwrap();
    let reference = r#"{"in":10,"str":{"pre":0,"str":"alias"}}
{"def":{"all":[10],"hints":"opaque","levelParams":[],"name":10,"safety":"safe","type":1,"value":3}}
"#;
    let (result, _, entries) = run(&format!("{prefix}{reference}{{\"inductive\"{group}"));
    assert_eq!(result, Err(Invalid("unknown constant")));
    assert!(entries.is_empty());
    let (result, _, entries) = run(&format!("{BOX}{reference}"));
    result.unwrap();
    assert_eq!(entries.len(), 4);
    assert!(entries[&NameId(10)].recursor.is_none());
}

#[test]
fn shared_namespace_preflights_every_member() {
    let (prefix, group) = BOX.split_once(r#"{"inductive""#).unwrap();
    for name in [1, 3, 5] {
        let ordinary = json!({"def":{"all":[name],"hints":"opaque","levelParams":[],"name":name,"safety":"safe","type":1,"value":28}});
        let input = format!(
            "{prefix}{{\"ie\":28,\"lam\":{{\"binderInfo\":\"default\",\"body\":2,\"name\":2,\"type\":0}}}}\n{ordinary}\n"
        );
        let (result, _, before) = run(&input);
        result.unwrap();
        let (result, _, after) = run(&format!("{input}{{\"inductive\"{group}"));
        assert_eq!(result, Err(Invalid("duplicate declaration name")));
        assert_eq!(after, before);
        if name == 5 {
            let alias = format!("{input}{{\"in\":10,\"str\":{{\"pre\":1,\"str\":\"rec\"}}}}\n");
            let group = change(group, r#""name":5"#, r#""name":10"#);
            let (result, _, after) = run(&format!("{alias}{{\"inductive\"{group}"));
            assert_eq!(result, Err(Invalid("duplicate declaration name")));
            assert_eq!(after, before);
        }
        let reversed = format!("{BOX}{}", &input[prefix.len()..]);
        assert_eq!(run(&reversed).0, Err(Invalid("duplicate declaration name")));
    }
    let alias = format!("{BOX}{{\"in\":10,\"str\":{{\"pre\":1,\"str\":\"rec\"}}}}\n");
    let duplicate = json!({"thm":{"all":[10],"levelParams":[],"name":10,"type":1,"value":2}});
    assert_eq!(
        run(&format!("{alias}{duplicate}\n")).0,
        Err(Invalid("duplicate declaration name"))
    );
    let second = change(STRUCTURES, r#""rhs":55"#, r#""rhs":54"#);
    let (result, records, entries) = run(&second);
    assert_eq!(result, Err(Invalid("inductive eliminator or rule")));
    assert_eq!((records, entries.len()), (81, 3));
    assert!(entries.contains_key(&NameId(6)));
}

fn declined(input: &str) {
    let (result, _, entries) = run(input);
    assert!(result.is_err());
    assert!(entries.is_empty());
}

#[test]
fn group_objects_require_exact_fields_before_publication() {
    let mut lines = STRUCTURES.split_inclusive('\n').take(81);
    let prefix: String = lines.by_ref().take(80).collect();
    let record: Value = serde_json::from_str(lines.next().unwrap()).unwrap();
    let line = record.to_string();
    let (result, _, before) = run(&prefix);
    result.unwrap();
    assert_eq!(before.len(), 3);
    let malformed = |line: &str| {
        let (result, parsed, after) = run(&format!("{prefix}{line}\n"));
        assert_eq!(result, Err(Malformed("invalid export record")), "{line}");
        assert_eq!(parsed, 80);
        assert_eq!(after, before);
    };
    for path in [
        "",
        "/inductive",
        "/inductive/types/0",
        "/inductive/ctors/0",
        "/inductive/recs/0",
        "/inductive/recs/0/rules/0",
    ] {
        let object = record.pointer(path).unwrap();
        let encoded = object.to_string();
        let replace = |value: &str| malformed(&change(&line, &encoded, value));
        let mut modified = object.clone();
        modified["unexpected"] = json!(true);
        replace(&modified.to_string());
        for (key, value) in object.as_object().unwrap() {
            let mut modified = object.clone();
            modified.as_object_mut().unwrap().remove(key);
            replace(&modified.to_string());
            modified[key] = Value::Null;
            replace(&modified.to_string());
            replace(&format!(r#"{{"{key}":{value},{}"#, &encoded[1..]));
        }
    }
}

#[test]
fn descriptive_flags_are_typed_but_do_not_authorize_rules() {
    for key in ["hasEta", "hasProjections"] {
        let path = format!("/inductive/types/0/{key}");
        let input = mutate(BOX, None, &path, json!("true"));
        let (result, _, entries) = run(&input);
        assert_eq!(result, Err(Malformed("invalid export record")));
        assert!(entries.is_empty());
        for flag in [false, true] {
            let input = mutate(BOX, None, &path, json!(flag));
            if key == "hasProjections" && !flag {
                let (result, _, entries) = run(&input);
                assert_eq!(result, Err(Invalid("eta requires projections")));
                assert!(entries.is_empty());
                run(&mutate(
                    &input,
                    None,
                    "/inductive/types/0/hasEta",
                    json!(false),
                ))
                .0
                .unwrap();
            } else {
                run(&input).0.unwrap();
            }
            declined(&change(&input, r#""rhs":27"#, r#""rhs":26"#));
        }
    }
}

#[test]
fn bad_references_and_metadata() {
    for (path, value) in [
        ("/types/0/isUnsafe", json!(true)),
        ("/ctors/0/isUnsafe", json!(true)),
        ("/recs/0/isUnsafe", json!(true)),
        ("/types/0/isRec", json!(true)),
        ("/types/0/numIndices", json!(1)),
        ("/types/0/numParams", json!(2)),
        ("/ctors/0/numFields", json!(2)),
        ("/types/0/isImpredicative", json!(true)),
        ("/types/0/isK", json!(true)),
        ("/types/0/hasLargeElim", json!(false)),
        ("/recs/0/k", json!(true)),
        ("/recs/0/levelParams", json!([])),
        ("/recs/0/rules/0/rhs", json!(28)),
        ("/recs/0/rules/0/rhs", json!(26)),
        ("/recs/0/rules/0/ctor", json!(1)),
        ("/recs/0/rules/0/nfields", json!(0)),
        ("/ctors/0/induct", json!(3)),
        ("/recs/0/name", json!(3)),
    ] {
        declined(&mutate(BOX, None, &format!("/inductive{path}"), value));
    }
    declined(&change(
        BOX,
        r#""isUnsafe":false"#,
        r#""isUnsafe":true,"isUnsafe":false"#,
    ));
    declined(&change(BOX, r#""isUnsafe":false,"#, ""));
    declined(&change(BOX, r#""us":[]"#, r#""us":[],"extra":true"#));
    declined(&change(BOX, r#""name":3,"us":[]"#, r#""name":4,"us":[]"#));
}

#[test]
fn formation_and_elimination_must_match() {
    for (id, path, value) in [
        (0, "/sort", 2),
        (2, "/bvar", 1),
        (3, "/const/name", 4),
        (5, "/app/arg", 2),
        (6, "/forallE/type", 8),
        (6, "/forallE/type", 28),
        (9, "/sort", 1),
        (11, "/const/name", 5),
        (15, "/app/fn", 12),
        (16, "/forallE/type", 2),
        (18, "/app/fn", 4),
        (23, "/app/fn", 2),
        (24, "/lam/type", 4),
        (25, "/lam/type", 10),
    ] {
        declined(&mutate(BOX, Some(id), path, json!(value)));
    }
    declined(&mutate(BOX, Some(3), "/const/us", json!([1])));
    declined(&change(BOX, r#""ie":27,"lam""#, r#""ie":27,"forallE""#));
    declined(&change(BOX, r#""arg":2,"fn":4"#, r#""arg":4,"fn":2"#));
}

#[test]
fn concealed_negative_occurrence() {
    let (prefix, group) = BOX.split_once(r#"{"inductive""#).unwrap();
    let mut input = prefix.to_owned();
    for (id, domain, body) in [(28, 8, 5), (29, 28, 5), (30, 0, 29)] {
        input.push_str(
            &json!({"ie":id,"forallE":{"binderInfo":"default","name":4,"type":domain,"body":body}})
                .to_string(),
        );
        input.push('\n');
    }
    input.push_str(r#"{"inductive""#);
    input.push_str(&change(group, r#""type":7"#, r#""type":30"#));
    let (result, _, entries) = run(&input);
    assert_eq!(result, Err(Invalid("negative recursive occurrence")));
    assert!(entries.is_empty());
}

#[test]
fn small_elimination_then_binary_structure() {
    let (result, records, entries) = run(MAGMA);
    result.unwrap();
    assert_eq!(records, MAGMA.lines().count());
    assert_eq!(entries.len(), 6);
    let info = entries[&NameId(1)].inductive.as_ref().unwrap();
    assert!(!info.has_projections);
    assert!(info.constructors[0].rhs.is_none());
    let isolated = MAGMA
        .replacen(MAGMA.lines().nth(53).unwrap(), "", 1)
        .replace("\n\n", "\n");
    run(&isolated).0.unwrap();
    for (id, path, value) in [
        (35, "/sort", 1),
        (39, "/const/us/0", 1),
        (47, "/const/us/0", 1),
        (46, "/forallE/type", 1),
        (58, "/forallE/body", 9),
        (59, "/lam/type", 46),
    ] {
        declined(&mutate(&isolated, Some(id), path, json!(value)));
    }
    declined(&mutate(
        &isolated,
        None,
        "/inductive/recs/0/levelParams",
        json!([18, 18]),
    ));
}
