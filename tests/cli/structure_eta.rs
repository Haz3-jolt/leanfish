use super::{append, primitives, verdict};
use serde_json::json;

#[test]
fn structure_eta_release_boundary() {
    for expression in [
        json!({"ie":7, "const":{"name":1, "us":[]}}),
        json!({"ie":7, "proj":{"typeName":1, "idx":0, "struct":1}}),
    ] {
        let export = append(primitives(), &[expression]);
        assert_eq!(verdict(&export, "unsupported"), "unsupported: expression\n");
    }
}
