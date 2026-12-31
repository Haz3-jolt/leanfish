use super::verdict;

#[test]
fn unresolved_quotient_prerequisites_decline() {
    let primitive = include_str!("../fixtures/quotient.ndjson");
    let forged = primitive.replace(r#""quot":{"kind":"ctor""#, r#""axiom":{"isUnsafe":false"#);
    assert_ne!(primitive, forged);
    for input in [primitive, &forged] {
        verdict(input, "unsupported");
    }
}
