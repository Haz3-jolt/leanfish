use super::{append, compare, definitions::definition, json, verdict};

#[test]
fn delta_checks_references_and_instantiated_sort() {
    let valid = include_str!("../fixtures/delta.ndjson");
    let (prefix, _) = valid.rsplit_once(r#"{"def":"#).unwrap();
    verdict(prefix, "");
    let missing = valid.replace(r#""us":[2]"#, r#""us":[]"#);
    assert!(verdict(&missing, "invalid").contains("universe arity mismatch"));
    let cycle = valid.replace(r#""const":{"name":1"#, r#""const":{"name":3"#);
    assert!(verdict(&cycle, "invalid").contains("unknown constant"));
    let invalid = valid.replace(r#""us":[2]"#, r#""us":[1]"#);
    assert_ne!(valid, invalid);
    verdict(valid, "");
    assert!(verdict(&invalid, "invalid").contains("type mismatch"));
}

#[test]
fn delta_checks_natural_literal_against_type_alias() {
    let naturals = include_str!("../fixtures/naturals.ndjson");
    let (nat, nat_to_nat, literal_one) = (1, 2, 37);
    for (body, category, lean_exit) in [(nat, "", 0), (nat_to_nat, "invalid", 1)] {
        let stream = append(
            naturals,
            &[
                json!({"in":20,"str":{"pre":0,"str":"deltaAlias"}}),
                definition(20, 0, body),
                json!({"ie":43,"const":{"name":20,"us":[]}}),
                json!({"in":21,"str":{"pre":0,"str":"deltaLiteral"}}),
                definition(21, 43, literal_one),
            ],
        );
        let (reason, lean) = compare(&stream, category, lean_exit);
        if body == nat_to_nat {
            assert_eq!(reason.trim_end(), "invalid: product type mismatch");
            if let Some(diagnostic) = lean {
                assert!(diagnostic.contains("(kernel) declaration type mismatch, 'deltaLiteral'"));
            }
        }
    }
}
