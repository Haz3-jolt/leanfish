use super::*;

const NATURALS: &str = include_str!("../fixtures/naturals.ndjson");

#[test]
fn checked_nat_export() {
    verdict(NATURALS, "");
    verdict(
        &NATURALS.replace(r#""natVal":"2""#, r#""natVal":"00\u0032""#),
        "",
    );
    verdict(
        &NATURALS.replace(
            "340282366920938463463374607431768211456",
            &"9".repeat(120_000),
        ),
        "",
    );
    verdict(
        &NATURALS.replace(r#""type":1,"value":36"#, r#""type":0,"value":36"#),
        "invalid",
    );
    verdict(
        &NATURALS.replace(r#""type":1,"value":36"#, r#""type":36,"value":36"#),
        "invalid",
    );
    verdict(
        &NATURALS.replace(r#""name":3,"us":[]"#, r#""name":3,"us":[1]"#),
        "invalid",
    );
}

#[test]
fn literal_application() {
    for (function, argument, expected) in [(11, 39, ""), (11, 1, "invalid"), (39, 1, "invalid")] {
        let stream = append(
            NATURALS,
            &[
                app(43, function, argument),
                json!({"in":20,"str":{"pre":0,"str":"applyNat"}}),
                json!({"def":{"all":[20],"hints":"abbrev","levelParams":[],"name":20,"safety":"safe","type":1,"value":43}}),
            ],
        );
        verdict(&stream, expected);
    }
}

#[test]
fn literal_requires_checked_group() {
    for stream in [
        NATURALS.replace(r#""str":"Nat""#, r#""str":"Other""#),
        NATURALS.replace(r#""str":"zero""#, r#""str":"other""#),
        NATURALS.replace(r#""str":"succ""#, r#""str":"other""#),
        NATURALS.replace(r#""pre":1,"str":"succ""#, r#""pre":0,"str":"Nat.succ""#),
        NATURALS
            .replace("zero", "temp")
            .replace("succ\"}", "zero\"}")
            .replace("temp", "succ"),
        format!(
            "{}{{\"ie\":36,\"natVal\":\"0\"}}",
            NATURALS.split_once(r#"{"inductive"#).unwrap().0
        ),
    ] {
        assert!(verdict(&stream, "unsupported").contains("unchecked natural type"));
    }
    let missing = append(IDENTITY, &[json!({"ie":7,"natVal":"0"})]);
    assert!(verdict(&missing, "unsupported").contains("unchecked natural type"));
    let forged = IDENTITY.replace("propId", "Nat");
    verdict(
        &append(&forged, &[json!({"ie":7,"natVal":"0"})]),
        "unsupported",
    );
    let header = NATURALS.split_once(r#"{"in":2"#).unwrap().0;
    let axiom = json!({"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}});
    verdict(
        &append(header, &[axiom, json!({"ie":1,"natVal":"0"})]),
        "unsupported",
    );
    verdict(&NATURALS.replace(r#""rhs":35"#, r#""rhs":24"#), "invalid");
}

#[test]
fn natural_syntax() {
    let bad = format!("{}x", "9".repeat(120_000));
    verdict(
        &append(NATURALS, &[json!({"ie":43,"natVal":bad})]),
        "malformed",
    );
    for payload in [
        "0", "null", "[]", "{}", "true", r#""""#, r#""-0""#, r#""+1""#, r#""１""#, r#"" 1""#,
        r#""1e3""#, r#""1.0""#,
    ] {
        verdict(
            &format!(r#"{IDENTITY}{{"ie":7,"natVal":{payload}}}"#),
            "malformed",
        );
    }
    verdict(
        &format!(r#"{IDENTITY}{{"ie":8,"natVal":"0"}}"#),
        "malformed",
    );
    verdict(
        &format!(r#"{IDENTITY}{{"ie":7,"natVal":"0","natVal":"1"}}"#),
        "malformed",
    );
    verdict(
        &format!(
            r#"{}{{"ie":7,"natVal":"0"}}"#,
            IDENTITY.replace("3.2.0", "3.1.0")
        ),
        "unsupported",
    );
}

#[test]
fn canonical_literal_indices() {
    for (left, digits, expected) in [
        (6, "000", ""),
        (36, "0", ""),
        (37, "001", ""),
        (41, "1", ""),
        (42, "0002", ""),
        (42, "3", "invalid"),
        (42, "1", "invalid"),
        (42, "4294967296", "unsupported"),
        (37, "0", "invalid"),
        (39, "0340282366920938463463374607431768211456", ""),
        (39, "340282366920938463463374607431768211457", "invalid"),
        (36, "340282366920938463463374607431768211456", "invalid"),
    ] {
        let stream = append(
            NATURALS,
            &[
                json!({"ie":43,"natVal":digits}),
                json!({"ie":44,"sort":0}),
                binder(45, "forallE", 1, 44),
                app(46, 5, left),
                json!({"ie":47,"bvar":1}),
                app(48, 47, 43),
                binder(49, "forallE", 46, 48),
                binder(50, "forallE", 45, 49),
                binder(51, "lam", 46, 5),
                binder(52, "lam", 45, 51),
                json!({"in":20,"str":{"pre":0,"str":"transport"}}),
                theorem(20, 50, 52),
            ],
        );
        verdict(&stream, expected);
    }
}
