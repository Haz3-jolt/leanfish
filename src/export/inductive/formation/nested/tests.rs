use super::*;
use crate::{check_records, kernel::PrefixCache};

const TREE: &str = include_str!("../../../../../tests/fixtures/nested.ndjson");

fn check(input: &str) -> (Check<()>, Declarations) {
    let mut declarations = Declarations::new();
    let result = check_records(
        &mut Decoder::new(input.as_bytes()),
        &mut PrefixCache::default(),
        &mut declarations,
    );
    (result, declarations)
}

fn rollback(input: &str, changes: &[(&str, &str)]) {
    let (prefix, _) = input.rsplit_once(r#"{"inductive""#).unwrap();
    let (result, prior) = check(prefix);
    result.unwrap();
    for &(source, target) in changes {
        assert_eq!(input.matches(source).count(), 1, "{source}");
        let (result, retained) = check(&input.replace(source, target));
        assert!(result.is_err(), "accepted {target}");
        assert_eq!(retained, prior, "published part of {target}");
    }
}

fn reject_forged_indices(input: &str, recursors: &[u32]) {
    let (prefix, _) = input.rsplit_once(r#"{"inductive""#).unwrap();
    let (result, prior) = check(prefix);
    result.unwrap();
    for name in recursors {
        let source = format!(r#""name":{name},"numIndices":0"#);
        let target = format!(r#""name":{name},"numIndices":1"#);
        assert_eq!(input.matches(&source).count(), 1, "{source}");
        let (result, retained) = check(&input.replace(&source, &target));
        assert_eq!(result, Err(Invalid("nested inductive recursor")), "{name}");
        assert_eq!(retained, prior, "published part of {target}");
    }
}

#[test]
fn recursor_indices_are_checked_before_arity_reduction() {
    reject_forged_indices(TREE, &[25, 29]);
    let shortened = TREE.replace(r#""type":153"#, r#""type":152"#);
    assert_eq!(
        check(&shortened).0,
        Err(Unsupported("inductive arity requires reduction"))
    );
}

#[test]
fn auxiliary_name_collision_preserves_prior_signatures() {
    let (prefix, group) = TREE.rsplit_once(r#"{"inductive""#).unwrap();
    let occupied = r#"{"ie":181,"sort":0}
{"ie":182,"forallE":{"type":181,"body":181,"name":0,"binderInfo":"default"}}
{"ie":183,"lam":{"type":181,"body":3,"name":0,"binderInfo":"default"}}
{"def":{"all":[29],"name":29,"type":182,"value":183,"levelParams":[],"hints":"opaque","safety":"safe"}}
"#;
    let (result, prior) = check(&format!("{prefix}{occupied}"));
    result.unwrap();
    assert!(prior[&NameId(29)].body.is_some());
    let (result, retained) = check(&format!("{prefix}{occupied}{{\"inductive\"{group}"));
    assert_eq!(result, Err(Invalid("duplicate declaration name")));
    assert_eq!(retained, prior);
}

#[test]
fn nested_registration_is_atomic() {
    let (result, declarations) = check(TREE);
    result.unwrap();
    assert_eq!(declarations.len(), 8);
    for name in [22, 24, 25, 29] {
        assert!(declarations.contains_key(&NameId(name)));
    }
    let info = declarations[&NameId(22)].inductive.as_ref().unwrap();
    assert_eq!((info.num_motives, info.num_minors), (2, 3));
    assert!(declarations[&NameId(29)].inductive.is_none());
    let continued = format!("{TREE}{{\"ie\":181,\"sort\":0}}\n");
    assert_eq!(check(&continued), (Ok(()), declarations));
    rollback(
        TREE,
        &[
            (r#""numNested":1"#, r#""numNested":2"#),
            (r#""str":"rec_1""#, r#""str":"rec_0""#),
            (
                r#""name":1,"us":[0]},"ie":59"#,
                r#""name":1,"us":[1]},"ie":59"#,
            ),
            (
                r#""app":{"arg":62,"fn":59},"ie":63"#,
                r#""forallE":{"type":62,"body":62,"name":0,"binderInfo":"default"},"ie":63"#,
            ),
            (
                r#""numMotives":2,"numParams":2,"rules":[{"ctor":4"#,
                r#""numMotives":1,"numParams":2,"rules":[{"ctor":4"#,
            ),
            (
                r#""levelParams":[2],"name":29"#,
                r#""levelParams":[],"name":29"#,
            ),
            (r#""nfields":2,"rhs":144"#, r#""nfields":1,"rhs":144"#),
            (r#""nfields":2,"rhs":180"#, r#""nfields":1,"rhs":180"#),
            (r#",{"ctor":5,"nfields":2,"rhs":180}"#, ""),
            (
                r#""ctor":5,"nfields":2,"rhs":180"#,
                r#""ctor":4,"nfields":2,"rhs":180"#,
            ),
            (r#""arg":8,"fn":60"#, r#""arg":6,"fn":60"#),
            (r#""arg":102,"fn":98"#, r#""arg":95,"fn":98"#),
            (r#""arg":18,"fn":103"#, r#""arg":8,"fn":103"#),
            (r#""arg":6,"fn":168"#, r#""arg":3,"fn":168"#),
            (r#""arg":134,"fn":170"#, r#""arg":169,"fn":170"#),
            (r#""rhs":180"#, r#""rhs":144"#),
        ],
    );
}

#[test]
#[ignore = "requires the external Mathlib record 9824 prefix"]
fn syntax_registration_is_atomic() {
    let input = std::fs::read_to_string(std::env::var_os("MATHLIB_PREFIX").unwrap()).unwrap();
    let (result, declarations) = check(&input);
    result.unwrap();
    let info = declarations[&NameId(1640)].inductive.as_ref().unwrap();
    assert_eq!((info.num_motives, info.num_minors), (3, 7));
    for name in [1658, 1669, 1670] {
        assert!(declarations.contains_key(&NameId(name)));
    }
    reject_forged_indices(&input, &[1658, 1669, 1670]);
    rollback(
        &input,
        &[
            (r#""rhs":7869"#, r#""rhs":7755"#),
            (r#""rhs":7755"#, r#""rhs":7869"#),
            (r#""rhs":7804"#, r#""rhs":7834"#),
            (r#""arg":2,"fn":7856"#, r#""arg":4,"fn":7856"#),
        ],
    );
}
