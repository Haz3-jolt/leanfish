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
    verdict(export, "");
    for index in [0, 2, u32::MAX] {
        verdict(
            &export.replace(r#""idx":1"#, &format!(r#""idx":{index}"#)),
            "invalid",
        );
    }
    let disabled = export
        .replace(r#""hasEta":true"#, r#""hasEta":false"#)
        .replace(r#""hasProjections":true"#, r#""hasProjections":false"#);
    verdict(&disabled, "invalid");
    for index in [0, 1, u32::MAX] {
        let input =
            format!(r#"{IDENTITY}{{"ie":7,"proj":{{"typeName":1,"idx":{index},"struct":6}}}}"#);
        assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
    }
}

#[test]
fn unused_projection_is_not_checked_by_structure_publication() {
    let prefix = include_str!("../fixtures/nbox.ndjson");
    verdict(prefix, "");
    let input = format!(r#"{prefix}{{"ie":28,"proj":{{"typeName":1,"idx":0,"struct":2}}}}"#);
    assert_eq!(verdict(&input, "unsupported"), "unsupported: expression\n");
}
