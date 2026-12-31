use super::verdict;

#[test]
fn delta_checks_definition_before_unsupported_constant() {
    let valid = include_str!("../fixtures/delta.ndjson");
    let (prefix, _) = valid.split_once(r#"{"ie":2,"const"#).unwrap();
    verdict(prefix, "");
    let invalid = valid.replace(r#""us":[2]"#, r#""us":[1]"#);
    assert_ne!(valid, invalid);
    for input in [valid, &invalid] {
        verdict(input, "unsupported");
    }
}
