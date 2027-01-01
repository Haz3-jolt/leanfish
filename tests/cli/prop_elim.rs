use super::{Value, append, binder, json, lets::binding, verdict};

#[test]
fn prop_elim_authorization_boundary() {
    let export = include_str!("../fixtures/indexed.ndjson");
    verdict(export, "");
    let (prefix, last) = export.trim_end().rsplit_once('\n').unwrap();
    let prefix = format!("{prefix}\n");
    let hidden: Value = serde_json::from_str(last).unwrap();
    let mut forged = hidden.clone();
    forged["inductive"]["recs"][0]["rules"] = json!([{"ctor":34,"nfields":1,"rhs":41}]);
    assert_eq!(
        verdict(&append(&prefix, &[forged.clone()]), "invalid"),
        "invalid: incorrect computation rule count\n"
    );
    forged["inductive"]["types"][0]["hasLargeElim"] = json!(true);
    forged["inductive"]["recs"][0]["levelParams"] = json!([11, 2]);
    assert_eq!(
        verdict(&append(&prefix, &[forged.clone()]), "invalid"),
        "invalid: forbidden large elimination\n"
    );

    for mut record in [hidden, forged] {
        record["inductive"]["types"][0]["type"] = json!(144);
        let input = append(
            &prefix,
            &[
                json!({"il":6,"succ":0}),
                json!({"ie":140,"sort":6}),
                binding(141, 140, 3, 1),
                binder(142, "forallE", 2, 141),
                binder(143, "forallE", 1, 142),
                binder(144, "forallE", 0, 143),
                record,
            ],
        );
        assert_eq!(
            verdict(&input, "unsupported"),
            "unsupported: inductive result requires reduction\n"
        );
    }
}
