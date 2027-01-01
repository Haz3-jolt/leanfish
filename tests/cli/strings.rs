use super::{IDENTITY, append, primitives, theorem, verdict};
use serde_json::json;

#[test]
fn isolated_lean_literal_records() {
    for record in include_str!("../fixtures/string-literals.ndjson").lines() {
        assert_eq!(
            verdict(&format!("{IDENTITY}{record}"), "unsupported"),
            "unsupported: unchecked string prelude\n"
        );
    }
}

#[test]
fn invalid_utf8_in_string() {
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
fn malformed_string_and_byte_literals() {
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
        r#"{"ie":7,"byteArrayVal":[]}"#,
        r#"{"ie":7,"byteArrayVal":[171]}"#,
        r#"{"ie":7,"byteArrayVal":"abc"}"#,
        r#"{"ie":7,"byteArrayVal":"aB"}"#,
        r#"{"ie":7,"byteArrayVal":"\u0041b"}"#,
        r#"{"ie":7,"byteArrayVal":"0x61"}"#,
        r#"{"ie":7,"byteArrayVal":"é"}"#,
        r#"{"ie":6,"byteArrayVal":"61"}"#,
    ] {
        verdict(&format!("{IDENTITY}{record}"), "malformed");
    }
}

#[test]
fn names_do_not_authorize_literals() {
    for (name, record) in [
        ("String", r#"{"ie":7,"strVal":""}"#),
        ("String", r#"{"str\u0056al":"aé\u0000\ud83d\ude00","ie":7}"#),
        ("ByteArray", r#"{"ie":7,"byteArrayVal":"61c3a9"}"#),
        ("ByteArray", r#"{"ie":7,"byteArrayVal":"\u0061b"}"#),
        ("ByteArray", r#"{"ie":7,"byteArrayVal":"61e9"}"#),
    ] {
        let forged = IDENTITY.replace("propId", name);
        verdict(&forged, "");
        assert_eq!(
            verdict(&format!("{forged}{record}"), "unsupported"),
            "unsupported: unchecked string prelude\n"
        );
    }
}

#[test]
fn checked_definitions_do_not_authorize_literals() {
    for (name, literal) in [
        ("String", json!({"ie":8,"strVal":"aé"})),
        ("ByteArray", json!({"ie":8,"byteArrayVal":"61c3a9"})),
    ] {
        let prefix = append(
            &primitives().replace("propId", name),
            &[
                json!({"il":1,"succ":0}),
                json!({"ie":7,"sort":1}),
                json!({"def":{"name":1,"type":7,"value":0,"levelParams":[],"all":[1],
                    "safety":"safe","hints":"opaque"}}),
            ],
        );
        verdict(&prefix, "");
        assert_eq!(
            verdict(&append(&prefix, &[literal]), "unsupported"),
            "unsupported: unchecked string prelude\n"
        );
    }
}

#[test]
fn checked_nat_does_not_authorize_strings_or_bytes() {
    let naturals = include_str!("../fixtures/naturals.ndjson");
    for (name, literal) in [
        ("String", json!({"ie":43,"strVal":"aé"})),
        ("ByteArray", json!({"ie":43,"byteArrayVal":"61c3a9"})),
    ] {
        let prefix = naturals.replace("rawOne", name);
        assert_ne!(prefix, naturals);
        verdict(&prefix, "");
        assert_eq!(
            verdict(&append(&prefix, &[literal]), "unsupported"),
            "unsupported: unchecked string prelude\n"
        );
    }
}

#[test]
fn checked_inductives_do_not_authorize_literals() {
    for (fixture, family, next) in [
        (include_str!("../fixtures/inductives.ndjson"), "Hollow", 71),
        (include_str!("../fixtures/enumeration.ndjson"), "Switch", 22),
        (include_str!("../fixtures/singletons.ndjson"), "Marker", 44),
        (include_str!("../fixtures/structures.ndjson"), "Combine", 90),
    ] {
        for (name, literal) in [
            ("String", json!({"ie":next,"strVal":"aé"})),
            ("ByteArray", json!({"ie":next,"byteArrayVal":"61c3a9"})),
        ] {
            let prefix = fixture.replace(family, name);
            assert_ne!(prefix, fixture);
            verdict(&prefix, "");
            assert_eq!(
                verdict(&append(&prefix, &[literal]), "unsupported"),
                "unsupported: unchecked string prelude\n"
            );
        }
    }
}

#[test]
fn unsafe_definitions_do_not_authorize_proofs() {
    for (name, literal) in [
        ("String", json!({"ie":7,"strVal":"x"})),
        ("ByteArray", json!({"ie":7,"byteArrayVal":"ff"})),
    ] {
        let input = append(
            IDENTITY,
            &[
                json!({"in":4,"str":{"pre":0,"str":name}}),
                json!({"def":{"name":4,"type":0,"value":4,"levelParams":[],"all":[4],
                    "safety":"unsafe","hints":"opaque"}}),
                json!({"in":5,"str":{"pre":0,"str":"fake"}}),
                literal,
                theorem(5, 4, 7),
            ],
        );
        verdict(&input, "unsupported");
    }
}
