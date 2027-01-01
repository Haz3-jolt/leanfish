use super::verdict;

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
