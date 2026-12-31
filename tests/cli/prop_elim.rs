use super::{IDENTITY, append, binder, verdict};
use serde_json::json;

#[test]
fn prop_elim_authorization_boundary() {
    let header = IDENTITY.lines().next().unwrap().to_owned() + "\n";
    for large in [false, true] {
        let levels = if large { vec![4] } else { vec![] };
        let input = append(
            &header,
            &[
                json!({"in":1,"str":{"pre":0,"str":"Hidden"}}),
                json!({"in":2,"str":{"pre":1,"str":"mk"}}),
                json!({"in":3,"str":{"pre":1,"str":"rec"}}),
                json!({"in":4,"str":{"pre":0,"str":"u"}}),
                json!({"il":1,"param":4}),
                json!({"ie":0,"sort":0}),
                json!({"ie":1,"sort":1}),
                binder(2, "forallE", 0, 0),
                binder(3, "forallE", 0, u32::from(large)),
                binder(4, "forallE", 0, 2),
                binder(5, "forallE", 3, 4),
                binder(6, "forallE", 0, 5),
                json!({"inductive":{
                    "types":[{"name":1,"all":[1],"type":2,"levelParams":[],"ctors":[2],
                        "isUnsafe":false,"isRec":false,"isImpredicative":true,"isK":false,
                        "hasEta":false,"hasProjections":false,
                        "numParams":1,"numIndices":0,"numNested":0,"hasLargeElim":large}],
                    "ctors":[{"name":2,"type":4,"levelParams":[],"induct":1,"cidx":0,
                        "isUnsafe":false,"numParams":1,"numFields":1}],
                    "recs":[{"name":3,"type":6,"all":[1],"levelParams":levels,"numParams":1,
                        "isUnsafe":false,"k":false,
                        "numIndices":0,"numMotives":1,"numMinors":1,
                        "rules":[{"ctor":2,"nfields":1,"rhs":0}]}]
                }}),
            ],
        );
        assert_eq!(
            verdict(&input, "unsupported"),
            "unsupported: structure elimination mode\n"
        );
    }
}
