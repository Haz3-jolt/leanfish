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
    let prefix: String = export
        .split_inclusive('\n')
        .take_while(|line| !line.contains("\"proj\":"))
        .collect();
    verdict(&prefix, "");
    assert_eq!(verdict(export, "unsupported"), "unsupported: expression\n");
    for index in [0, 1, u32::MAX] {
        let input =
            format!(r#"{IDENTITY}{{"ie":7,"proj":{{"typeName":1,"idx":{index},"struct":6}}}}"#);
        assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
    }
}

#[test]
fn checked_structure_does_not_enable_projections() {
    let prefix = include_str!("../fixtures/nbox.ndjson");
    verdict(prefix, "");
    let input = format!(r#"{prefix}{{"ie":28,"proj":{{"typeName":1,"idx":0,"struct":2}}}}"#);
    assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
}
