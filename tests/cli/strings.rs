use super::{IDENTITY, append, definitions::definition, primitives, verdict};
use serde_json::json;

#[test]
fn malformed_strings() {
    for record in [
        r#"{"ie":7,"strVal":null}"#,
        r#"{"ie":7,"strVal":123}"#,
        r#"{"ie":7,"strVal":[97]}"#,
        r#"{"ie":7,"strVal":"\ud800"}"#,
        r#"{"ie":7,"strVal":"\udfff"}"#,
        r#"{"ie":7,"strVal":"\ud800\u0061"}"#,
        r#"{"ie":7,"strVal":"\x61"}"#,
        "{\"ie\":7,\"strVal\":\"\0\"}",
        r#"{"ie":7,"strVal":"a","str\u0056al":"b"}"#,
        r#"{"ie":7,"strVal":"a","byteArrayVal":"61"}"#,
        r#"{"ie":8,"strVal":"a"}"#,
    ] {
        verdict(&format!("{IDENTITY}{record}"), "malformed");
    }
    for bytes in [
        &b"\xc0\x80"[..],
        b"\xed\xa0\x80",
        b"\xf4\x90\x80\x80",
        b"\xff",
    ] {
        let mut stream = format!("{IDENTITY}{{\"ie\":7,\"strVal\":\"").into_bytes();
        stream.extend_from_slice(bytes);
        stream.extend_from_slice(b"\"}");
        assert!(matches!(
            leanfish::check_export(stream.as_slice()),
            Err(leanfish::CheckError::Malformed(_))
        ));
    }
}

#[test]
fn checked_names_do_not_authorize_strings() {
    let alias = append(
        &primitives().replace("propId", "String"),
        &[
            json!({"il":1,"succ":0}),
            json!({"ie":7,"sort":1}),
            definition(1, 7, 0),
        ],
    );
    for (fixture, family, next) in [
        (IDENTITY, "propId", 7),
        (include_str!("../fixtures/inductives.ndjson"), "Hollow", 71),
        (include_str!("../fixtures/enumeration.ndjson"), "Switch", 22),
        (include_str!("../fixtures/singletons.ndjson"), "Marker", 44),
        (include_str!("../fixtures/structures.ndjson"), "Combine", 90),
        (include_str!("../fixtures/naturals.ndjson"), "rawOne", 43),
        (alias.as_str(), "String", 8),
    ] {
        assert!(fixture.contains(family));
        let prefix = fixture.replace(family, "String");
        verdict(&prefix, "");
        let literal = format!(r#"{{"str\u0056al":"aé\u0000\ud83d\ude00","ie":{next}}}"#);
        assert_eq!(
            verdict(&format!("{prefix}{literal}"), "unsupported"),
            "unsupported: unchecked string prelude\n"
        );
    }
}
