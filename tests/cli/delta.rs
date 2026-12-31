use super::verdict;

#[test]
fn delta_requires_checked_definitions() {
    let valid = include_str!("../fixtures/delta.ndjson");
    let invalid = valid.replace(r#""us":[2]"#, r#""us":[1]"#);
    assert_ne!(valid, invalid);
    for input in [valid, &invalid] {
        verdict(input, "unsupported");
    }
}
