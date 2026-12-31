use super::verdict;

const ORDER: &str = include_str!("../fixtures/imax-order.ndjson");

#[test]
fn imax_order_valid() {
    verdict(ORDER, "");
}

#[test]
fn imax_order_invalid() {
    let invalid = ORDER
        .replace(r#""max":[3,4]"#, r#""max":[1,3]"#)
        .replace(r#""sort":4"#, r#""sort":3"#);
    assert_eq!(
        verdict(&invalid, "invalid").trim(),
        "invalid: proof type mismatch"
    );
}
