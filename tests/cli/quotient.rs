use super::verdict;

#[test]
fn unresolved_quotient_prerequisites_decline() {
    let primitive = include_str!("../fixtures/quotient.ndjson");
    let start = primitive.find(r#"{"quot":{"kind":"type""#).unwrap();
    let end = start + primitive[start..].find('\n').unwrap();
    let forged = primitive.replace(r#""quot":{"kind":"ctor""#, r#""axiom":{"isUnsafe":false"#);
    assert_ne!(primitive, forged);
    for input in [&primitive[..=end], primitive, &forged] {
        assert_eq!(verdict(input, "unsupported"), "unsupported: declaration\n");
    }
}
