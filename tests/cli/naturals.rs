use super::{IDENTITY, append, verdict};
use serde_json::{Value, json};

const EXPORT: &str = include_str!("../fixtures/naturals.ndjson");

#[test]
fn malformed_naturals() {
    for value in [
        json!(0),
        json!(-1),
        json!(1.5),
        json!(null),
        json!(true),
        json!([]),
        json!({}),
        json!(""),
        json!("+1"),
        json!("-0"),
        json!(" 1"),
        json!("0\n"),
        json!("1e3"),
        json!("1.0"),
        json!("0x10"),
        json!("１"),
        json!("1_2"),
        json!("12\0"),
    ] {
        verdict(
            &append(IDENTITY, &[json!({"ie":7,"natVal":value})]),
            "malformed",
        );
    }
    for line in [
        r#"{"ie":6,"natVal":"1"}"#,
        r#"{"ie":8,"natVal":"1"}"#,
        r#"{"il":7,"natVal":"1"}"#,
        r#"{"ie":7,"natVal":"0","nat\u0056al":"1"}"#,
        r#"{"ie":7,"natVal":"0","strVal":"1"}"#,
    ] {
        verdict(&format!("{IDENTITY}{line}"), "malformed");
    }
}

#[test]
fn naturals_require_checked_type() {
    verdict(EXPORT, "unsupported");
    let records = EXPORT
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap());
    let mut count = 0;
    for record in records.filter(|record| record.get("natVal").is_some()) {
        let input = append(IDENTITY, &[json!({"ie":7,"natVal":record["natVal"]})]);
        assert_eq!(
            verdict(&input, "unsupported"),
            "unsupported: unchecked natural type\n"
        );
        count += 1;
    }
    assert_eq!(count, 5);
    for prefix in [IDENTITY.to_owned(), IDENTITY.replace("propId", "Nat")] {
        let input = format!(r#"{prefix}{{"natVal":"00\u0032","ie":7}}"#);
        assert_eq!(
            verdict(&input, "unsupported"),
            "unsupported: unchecked natural type\n"
        );
    }
    let forged = append(
        IDENTITY,
        &[
            json!({"in":4,"str":{"pre":0,"str":"Nat"}}),
            json!({"axiom":{"name":4,"type":0,"levelParams":[],"isUnsafe":false}}),
            json!({"ie":7,"natVal":"0"}),
        ],
    );
    assert_eq!(verdict(&forged, "unsupported"), "unsupported: axiom\n");
    for key in ["strVal", "byteArrayVal"] {
        let input = append(IDENTITY, &[json!({"ie":7,key:"10"})]);
        assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
    }
}
