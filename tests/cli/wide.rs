use super::*;

fn compare(input: &str, category: &str, lean_exit: i32) {
    verdict(input, category);
    let Some(lean) = std::env::var_os("LEANFISH_TEST_LEANCHECKER") else {
        return;
    };
    let mut child = Command::new(lean)
        .args(["--from-export", "/dev/stdin"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    assert_eq!(child.wait().unwrap().code(), Some(lean_exit));
}

#[test]
fn wide_universe_domains() {
    let mut records = Vec::new();
    for slot in 0..129 {
        records.push(json!({"in":slot+4,"str":{"pre":0,"str":format!("u{slot}")}}));
        records.push(json!({"il":slot+1,"param":slot+4}));
    }
    records.extend([
        json!({"il":130,"max":[64,66]}),
        json!({"il":131,"max":[65,100]}),
        json!({"il":132,"imax":[130,131]}),
        json!({"il":133,"imax":[130,65]}),
        json!({"il":134,"imax":[130,100]}),
        json!({"il":135,"max":[133,134]}),
        json!({"il":136,"max":[130,131]}),
    ]);
    let prefix = append(primitives(), &records);
    let fixture = |width, domain, annotation| {
        let mut decl = theorem(1, 9, 10);
        decl["thm"]["levelParams"] = json!((4..4 + width).collect::<Vec<_>>());
        append(
            &prefix,
            &[
                json!({"ie":7,"sort":domain}),
                json!({"ie":8,"sort":annotation}),
                binder(9, "forallE", 7, 4),
                binder(10, "lam", 8, 6),
                decl,
            ],
        )
    };
    compare(&fixture(65, 65, 65), "", 0);
    let valid = fixture(100, 132, 135);
    compare(&valid, "", 0);
    for (domain, annotation) in [(132, 136), (133, 134), (65, 1), (66, 2), (100, 36)] {
        compare(&fixture(100, domain, annotation), "invalid", 1);
    }
    compare(&fixture(99, 100, 100), "invalid", 1);
    compare(&fixture(128, 128, 64), "invalid", 1);
    compare(&fixture(129, 129, 129), "unsupported", 0);

    for (codomain, category, lean_exit) in [(135, "", 0), (136, "invalid", 1)] {
        let definition = append(
            &prefix,
            &[
                json!({"ie":7,"sort":132}),
                json!({"ie":8,"sort":codomain}),
                binder(9, "forallE", 7, 8),
                binder(10, "lam", 7, 1),
                json!({"def":{"all":[1],"name":1,"type":9,"value":10,"safety":"safe",
                              "hints":"abbrev","levelParams":(4..104).collect::<Vec<_>>()}}),
            ],
        );
        compare(&definition, category, lean_exit);
    }

    let mut arguments: Vec<_> = (1..=100).collect();
    for lean_exit in [0, 1] {
        let mut instance = theorem(2, 9, 11);
        instance["thm"]["levelParams"] = json!((4..104).collect::<Vec<_>>());
        let reference = json!({"ie":11,"const":{"name":1,"us":arguments}});
        compare(
            &append(&valid, &[reference, instance]),
            "unsupported",
            lean_exit,
        );
        arguments.swap(64, 65);
    }
}
