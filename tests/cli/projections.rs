use super::{IDENTITY, verdict};

#[test]
fn projection_payload_is_exact() {
    for payload in [
        r#"{"typeName":1,"struct":6}"#,
        r#"{"typeName":1,"struct":6,"idx":-1}"#,
        r#"{"typeName":1,"struct":6,"idx":"0"}"#,
        r#"{"typeName":1,"struct":6,"idx":0,"idx":1}"#,
        r#"{"typeName":1,"struct":6,"idx":0,"hasProjections":true}"#,
    ] {
        verdict(
            &format!("{IDENTITY}{{\"ie\":7,\"proj\":{payload}}}"),
            "malformed",
        );
    }
}

#[test]
fn projection_requires_verified_declarations() {
    let export = include_str!("../fixtures/prod-snd.ndjson");
    for input in [
        export.to_owned(),
        export.replace("Prod", "RenamedPair"),
        export.replace(r#""idx":0"#, r#""idx":2"#),
        export.replace(r#""typeName":1"#, r#""typeName":6"#),
        export.replace(r#""struct":16"#, r#""struct":5"#),
    ] {
        verdict(&input, "unsupported");
    }
    for index in [0, 1, u32::MAX] {
        let input =
            format!(r#"{IDENTITY}{{"ie":7,"proj":{{"typeName":1,"idx":{index},"struct":6}}}}"#);
        assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
    }
}
