#[path = "../src/indexed.rs"]
mod indexed;

use indexed::{Candidate, Error, Flags, Signature, Term, Term::*};
use serde_json::Value;

const EXPORT: &str = include_str!("fixtures/indexed.ndjson");

fn number(value: &Value) -> u32 {
    value.as_u64().unwrap().try_into().unwrap()
}

fn signature(value: &Value) -> Signature {
    Signature {
        name: number(&value["name"]),
        params: value["levelParams"]
            .as_array()
            .unwrap()
            .iter()
            .map(number)
            .collect(),
        ty: number(&value["type"]),
    }
}

fn candidate(group: &Value) -> Candidate {
    for part in ["types", "ctors", "recs"] {
        assert_eq!(group[part].as_array().unwrap().len(), 1);
    }
    let family = &group["types"][0];
    let ctor = &group["ctors"][0];
    let rec = &group["recs"][0];
    let rules = rec["rules"].as_array().unwrap();
    assert!(rules.len() <= 1);
    Candidate {
        family: signature(family),
        ctor: signature(ctor),
        rec: signature(rec),
        params: number(&family["numParams"]),
        indices: number(&family["numIndices"]),
        fields: number(&ctor["numFields"]),
        rhs: rules.first().map(|rule| number(&rule["rhs"])),
        flags: Flags {
            large: family["hasLargeElim"].as_bool().unwrap(),
            is_k: family["isK"].as_bool().unwrap(),
            rec_k: rec["k"].as_bool().unwrap(),
            impredicative: family["isImpredicative"].as_bool().unwrap(),
            eta: family["hasEta"].as_bool().unwrap(),
            projections: family["hasProjections"].as_bool().unwrap(),
            recursive: family["isRec"].as_bool().unwrap(),
            unsafe_decl: [family, ctor, rec]
                .iter()
                .any(|decl| decl["isUnsafe"].as_bool().unwrap()),
        },
    }
}

fn fixture() -> (Vec<Term>, Vec<Candidate>, Vec<(Signature, u32)>) {
    let mut levels = vec![0];
    let mut terms = Vec::new();
    let mut groups = Vec::new();
    let mut calls = Vec::new();
    for line in EXPORT.lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        let level = |index: &Value| levels[number(index) as usize];
        if row.get("il").is_some() {
            levels.push(number(&row["param"]));
        } else if let Some(id) = row.get("ie") {
            assert_eq!(terms.len(), number(id) as usize);
            terms.push(if let Some(sort) = row.get("sort") {
                Sort(level(sort))
            } else if let Some(var) = row.get("bvar") {
                Var(number(var))
            } else if let Some(constant) = row.get("const") {
                let name = number(&constant["name"]);
                match constant["us"].as_array().unwrap().as_slice() {
                    [param] => Const(name, level(param)),
                    [first, second] => Rec(name, level(first), level(second)),
                    _ => panic!("unexpected fixture universe arity"),
                }
            } else if let Some(app) = row.get("app") {
                App(number(&app["fn"]), number(&app["arg"]))
            } else if let Some(pi) = row.get("forallE") {
                Pi(number(&pi["type"]), number(&pi["body"]))
            } else {
                Lam(number(&row["lam"]["type"]), number(&row["lam"]["body"]))
            });
        } else if let Some(group) = row.get("inductive") {
            groups.push(candidate(group));
        } else if let Some(def) = row.get("def") {
            calls.push((signature(def), number(&def["value"])));
        }
    }
    (terms, groups, calls)
}

#[test]
fn renamed_families_compute_on_reflexivity() {
    let (terms, groups, calls) = fixture();
    assert_eq!((groups.len(), calls.len()), (3, 2));
    assert_ne!(groups[0].family.name, groups[1].family.name);
    for (index, (probe, value)) in calls.iter().enumerate() {
        let elim = groups[index].validate(&terms).unwrap();
        let seed = elim.compute(probe, *value).unwrap();
        assert_eq!(terms[seed as usize], Var(0));
        assert!(
            groups[1 - index]
                .validate(&terms)
                .unwrap()
                .compute(probe, *value)
                .is_err()
        );
    }
}

#[test]
fn isolated_validation_never_authorizes_exports() {
    let mut prefix = String::new();
    for line in EXPORT.lines() {
        prefix.push_str(line);
        prefix.push('\n');
        let row: Value = serde_json::from_str(line).unwrap();
        if row.get("inductive").is_some() || row.get("def").is_some() {
            assert!(matches!(
                leanfish::check_export(prefix.as_bytes()),
                Err(leanfish::CheckError::Unsupported(_))
            ));
        }
    }
}

#[test]
fn flags_cannot_authorize_hidden_data_or_forged_counts() {
    let (terms, mut groups, _) = fixture();
    let mut hidden = groups.pop().unwrap();
    assert_eq!(hidden.validate(&terms).err(), Some(Error::Unsupported));
    hidden.flags.large = true;
    assert_eq!(hidden.validate(&terms).err(), Some(Error::Invalid));
    hidden.flags = groups[0].flags;
    assert_eq!(hidden.validate(&terms).err(), Some(Error::Invalid));
    hidden.fields = 0;
    hidden.rec = groups[0].rec.clone();
    hidden.rhs = groups[0].rhs;
    assert_eq!(hidden.validate(&terms).err(), Some(Error::Invalid));
    let mut different_split = groups[0].clone();
    different_split.params = 1;
    different_split.indices = 2;
    different_split.fields = 1;
    assert_eq!(
        different_split.validate(&terms).err(),
        Some(Error::Unsupported)
    );
    for change in [
        |group: &mut Candidate| group.params = 1,
        |group: &mut Candidate| group.indices = 0,
        |group: &mut Candidate| group.fields = 1,
        |group: &mut Candidate| group.rhs = None,
        |group: &mut Candidate| group.flags.rec_k = false,
        |group: &mut Candidate| group.flags.large = false,
        |group: &mut Candidate| group.ctor.params.clear(),
        |group: &mut Candidate| group.rec.params.reverse(),
        |group: &mut Candidate| group.rec.params[0] = group.family.params[0],
    ] {
        let mut forged = groups[0].clone();
        change(&mut forged);
        assert_eq!(forged.validate(&terms).err(), Some(Error::Invalid));
    }
}

fn terminal(terms: &[Term], mut root: u32) -> usize {
    while let Pi(_, body) | Lam(_, body) = terms[root as usize] {
        root = body;
    }
    root as usize
}

#[test]
fn constructor_motive_major_and_rule_are_checked() {
    let (terms, groups, _) = fixture();
    for group in &groups[..2] {
        let ctor = terminal(&terms, group.ctor.ty);
        let result = terminal(&terms, group.rec.ty);
        let mut last = group.rhs.unwrap();
        while let Lam(_, next) = terms[last as usize] {
            if !matches!(terms[next as usize], Lam(..)) {
                break;
            }
            last = next;
        }
        let Lam(seed, rule) = terms[last as usize] else {
            panic!()
        };
        let App(partial, _) = terms[ctor] else {
            panic!()
        };
        let App(at_type, _) = terms[partial as usize] else {
            panic!()
        };
        let App(family, _) = terms[at_type as usize] else {
            panic!()
        };
        let App(motive, _) = terms[result] else {
            panic!()
        };
        let mut binder = group.rec.ty;
        let mut domains = Vec::new();
        while let Pi(domain, body) = terms[binder as usize] {
            domains.push(domain);
            binder = body;
        }
        let wrong = terms.iter().position(|term| *term == Var(1)).unwrap() as u32;
        for (site, replacement) in [
            (ctor, App(partial, wrong)),
            (family as usize, Const(group.family.name, 0)),
            (
                family as usize,
                Const(group.ctor.name, group.family.params[0]),
            ),
            (result, App(motive, wrong)),
            (last as usize, Lam(seed, wrong)),
            (last as usize, Lam(wrong, rule)),
            (domains[2] as usize, Sort(0)),
            (domains[3] as usize, Var(0)),
            (domains[5] as usize, terms[ctor]),
            (group.rhs.unwrap() as usize, Lam(wrong, rule)),
        ] {
            let mut forged = terms.clone();
            forged[site] = replacement;
            assert_eq!(group.validate(&forged).err(), Some(Error::Invalid));
        }
    }
}

#[test]
fn wrong_index_major_and_universe_do_not_compute() {
    let (terms, groups, calls) = fixture();
    let (probe, value) = &calls[0];
    let call = terminal(&terms, *value);
    let App(at_index, major) = terms[call] else {
        panic!()
    };
    let App(prefix, index) = terms[at_index as usize] else {
        panic!()
    };
    let App(with_motive, _) = terms[prefix as usize] else {
        panic!()
    };
    let App(ctor, _) = terms[major as usize] else {
        panic!()
    };
    let wrong = terms.iter().position(|term| *term == Var(1)).unwrap() as u32;
    let head = terms
        .iter()
        .position(|term| matches!(term, Rec(..)))
        .unwrap();
    let Rec(name, motive, level) = terms[head] else {
        panic!()
    };
    for (site, replacement) in [
        (at_index as usize, App(prefix, wrong)),
        (major as usize, App(ctor, wrong)),
        (head, Rec(name, level, motive)),
        (head, Rec(name, 0, level)),
        (prefix as usize, App(with_motive, wrong)),
        (call, App(at_index, index)),
        (terminal(&terms, probe.ty), App(ctor, wrong)),
    ] {
        let mut forged = terms.clone();
        forged[site] = replacement;
        assert!(
            groups[0]
                .validate(&forged)
                .unwrap()
                .compute(probe, *value)
                .is_err()
        );
    }
}
