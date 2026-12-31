use super::{append, verdict};
use serde_json::json;

#[test]
fn structure_eta_release_boundary() {
    let record = include_str!("../fixtures/nbox.ndjson");
    verdict(record, "");
    let projection = json!({"ie":28, "proj":{"typeName":1, "idx":0, "struct":2}});
    let export = append(record, &[projection]);
    assert_eq!(verdict(&export, "unsupported"), "unsupported: expression\n");
}
