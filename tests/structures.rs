use leanfish::{CheckError, check_export};

#[test]
fn checked_structures_and_downstream_definitions() {
    for input in [
        include_str!("fixtures/nbox.ndjson"),
        include_str!("fixtures/structures.ndjson"),
    ] {
        check_export(input.as_bytes()).unwrap();
        let forged = input.replacen(r#""rhs":27"#, r#""rhs":26"#, 1);
        assert_eq!(
            check_export(forged.as_bytes()),
            Err(CheckError::Invalid("structure eliminator or rule"))
        );
    }
    for input in [
        include_str!("fixtures/magma.ndjson"),
        include_str!("fixtures/zero-add-eq.ndjson"),
    ] {
        assert_eq!(
            check_export(input.as_bytes()),
            Err(CheckError::Unsupported("structure shape"))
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
