use leanfish::{CheckError, check_export};

#[test]
fn structure_authorization_is_disabled() {
    for input in [
        include_str!("fixtures/nbox.ndjson"),
        include_str!("fixtures/magma.ndjson"),
        include_str!("fixtures/structures.ndjson"),
    ] {
        assert_eq!(
            check_export(input.as_bytes()),
            Err(CheckError::Unsupported("expression"))
        );
    }
    let theorem = include_str!("fixtures/identity.ndjson");
    let definition = theorem.replace(r#""thm":{"#, r#""def":{"safety":"safe","hints":"opaque","#);
    check_export(definition.as_bytes()).unwrap();
    let invalid = definition.replace(r#""bvar":0"#, r#""bvar":1"#);
    assert!(matches!(
        check_export(invalid.as_bytes()),
        Err(CheckError::Invalid(_))
    ));
}
