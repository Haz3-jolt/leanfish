use super::super::Line;
use super::*;

const CHECKED: CheckedPrelude = CheckedPrelude {
    string: NameId(17),
    byte_array: NameId(23),
};

fn typed(record: &str) -> TypedLiteral {
    let Line::StringLiteral { value, .. } = serde_json::from_str(record).unwrap() else {
        panic!("expected a string or byte array");
    };
    value.infer(Some(&CHECKED)).unwrap()
}

#[test]
fn lean_utf8_pairs_have_equal_bytes_not_equal_types() {
    let mut records = include_str!("../../../tests/fixtures/string-literals.ndjson").lines();
    for expected in [
        &b"a\xc3\xa9"[..],
        b"\0\n\"\\\xe2\x82\xac\xf0\x9f\x98\x80",
        b"",
    ] {
        let text = typed(records.next().unwrap());
        let array = typed(records.next().unwrap());
        assert_eq!(text.ty, CHECKED.string);
        assert_eq!(array.ty, CHECKED.byte_array);
        assert_eq!(text.bytes, expected);
        assert_eq!(text.bytes, array.bytes);
        assert_ne!(text, array);
    }
    assert!(records.next().is_none());
}

#[test]
fn escapes_preserve_scalars_without_normalization_or_latin1() {
    let text = typed(r#"{"ie":0,"strVal":"a\u00e9"}"#);
    assert_eq!(text, typed(r#"{"ie":0,"strVal":"aé"}"#));
    assert_ne!(text, typed(r#"{"ie":0,"strVal":"ae\u0301"}"#));
    let latin1 = typed(r#"{"ie":0,"byteArrayVal":"61e9"}"#);
    assert_eq!(latin1.bytes, [97, 233]);
    assert_ne!(text.bytes, latin1.bytes);
    assert_eq!(
        typed(r#"{"ie":0,"strVal":"\ud83d\ude00\u0000\/\b\f\r\t"}"#).bytes,
        typed(r#"{"ie":0,"byteArrayVal":"f09f9880002f080c0d09"}"#).bytes
    );
}
