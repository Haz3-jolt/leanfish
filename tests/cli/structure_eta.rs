use super::{append, verdict};
use serde_json::json;

#[test]
fn structure_eta_release_boundary() {
    let singletons = include_str!("../fixtures/singletons.ndjson");
    verdict(singletons, "");
    let token_rec_type = 11;
    let minor = 44;
    let receiver = 4;
    for body in [minor, receiver] {
        let export = append(
            singletons,
            &[
                json!({"in":22,"str":{"pre":0,"str":"rebuildToken"}}),
                json!({"ie":44,"bvar":1}),
                json!({"ie":45,"lam":{"binderInfo":"default","body":body,"name":7,"type":1}}),
                json!({"ie":46,"lam":{"binderInfo":"default","body":45,"name":8,"type":6}}),
                json!({"ie":47,"lam":{"binderInfo":"implicit","body":46,"name":6,"type":3}}),
                json!({"def":{"name":22,"all":[22],"levelParams":[5,2],"type":token_rec_type,
                    "value":47,"safety":"safe","hints":"abbrev"}}),
            ],
        );
        assert_eq!(
            verdict(&export, "unsupported"),
            "unsupported: constant in scoped product\n"
        );
    }
}
