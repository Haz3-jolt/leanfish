use super::{app, append, binder, definitions::definition, json, theorem, verdict};

fn composition(projection: bool, payload: u32) -> String {
    let mut identity = definition(10, 30, 32);
    identity["def"]["levelParams"] = json!([6]);
    let result = if projection {
        json!({"ie":45,"proj":{"typeName":1,"idx":0,"struct":37}})
    } else {
        app(45, 44, 37)
    };
    append(
        &include_str!("../fixtures/nbox.ndjson").replace("NBox", "Parcel"),
        &[
            json!({"in":10,"str":{"pre":0,"str":"keep"}}),
            json!({"in":11,"str":{"pre":0,"str":"transport"}}),
            json!({"ie":28,"sort":0}),
            binder(29, "forallE", 2, 4),
            binder(30, "forallE", 9, 29),
            binder(31, "lam", 2, 2),
            binder(32, "lam", 9, 31),
            identity,
            json!({"ie":33,"const":{"name":10,"us":[1]}}),
            app(34, 33, 28),
            app(35, 34, payload),
            app(36, 11, 28),
            app(37, 36, 35),
            app(38, 3, 28),
            binder(39, "lam", 38, 28),
            binder(40, "lam", 28, 2),
            json!({"ie":41,"const":{"name":5,"us":[1]}}),
            app(42, 41, 28),
            app(43, 42, 39),
            app(44, 43, 40),
            result,
            json!({"ie":46,"letE":{"name":4,"type":28,"value":45,"body":2,"nondep":false}}),
            binder(47, "forallE", 4, 46),
            binder(48, "forallE", 28, 47),
            binder(49, "forallE", 28, 48),
            binder(50, "lam", 4, 2),
            binder(51, "lam", 28, 50),
            binder(52, "lam", 28, 51),
            theorem(11, 49, 52),
        ],
    )
}

#[test]
fn composed_conversion() {
    for projection in [false, true] {
        let valid = composition(projection, 12);
        verdict(&valid, "");
        verdict(&composition(projection, 4), "invalid");
        verdict(&composition(projection, 2), "invalid");
        for (from, to) in [
            (r#""name":10,"us":[1]"#, r#""name":10,"us":[0]"#),
            (r#""name":10,"us":[1]"#, r#""name":11,"us":[1]"#),
            (r#""value":45"#, r#""value":0"#),
        ] {
            assert!(valid.contains(from));
            verdict(&valid.replace(from, to), "invalid");
        }
        if projection {
            verdict(
                &valid.replace("\"hasProjections\":true", "\"hasProjections\":false"),
                "invalid",
            );
            verdict(
                &valid
                    .replace("\"hasProjections\":true", "\"hasProjections\":false")
                    .replace("\"hasEta\":true", "\"hasEta\":false"),
                "invalid",
            );
            verdict(&valid.replace("\"idx\":0", "\"idx\":1"), "invalid");
            verdict(
                &valid.replace("\"typeName\":1", "\"typeName\":3"),
                "invalid",
            );
        } else {
            verdict(
                &valid.replace(r#""arg":40,"fn":43"#, r#""arg":39,"fn":43"#),
                "invalid",
            );
        }
    }
}
