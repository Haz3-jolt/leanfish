use super::{
    Value, app, append, binder, definitions::definition, json, primitives, theorem, verdict,
};

#[test]
fn shared_product_signature_is_formed_once() {
    fn check(terms: &[Value], domain: u32, expected: [&str; 2]) {
        let prefix = append(primitives(), terms);
        for (body, expected) in [6, 0].into_iter().zip(expected) {
            let binders = [
                binder(domain + 1, "forallE", domain, 4),
                binder(domain + 2, "lam", domain, body),
            ];
            let prefix = append(&prefix, &binders);
            for declare in [definition, theorem] {
                let declaration = declare(1, domain + 1, domain + 2);
                let message = verdict(&append(&prefix, &[declaration]), expected);
                if expected == "unsupported" {
                    assert!(message.contains("scoped product limit"));
                }
            }
        }
    }

    fn balanced(terms: &mut Vec<Value>, leaves: u32) -> u32 {
        if leaves == 1 {
            return 0;
        }
        let domain = balanced(terms, leaves / 2);
        let body = balanced(terms, leaves - leaves / 2);
        let index = 7 + terms.len() as u32;
        terms.push(binder(index, "forallE", domain, body));
        index
    }

    let decisive = ["", "invalid"];
    let over_budget = ["unsupported"; 2];
    for (last, extra, expected) in [
        (19, 17, decisive),
        (19, 19, decisive),
        (20, 20, decisive),
        (23, 23, over_budget),
    ] {
        let mut terms = vec![binder(7, "forallE", 0, 0)];
        for index in 8..=last {
            terms.push(binder(index, "forallE", index - 1, index - 1));
        }
        terms.push(binder(last + 1, "forallE", last, extra));
        check(&terms, last + 1, expected);
    }
    for (leaves, expected) in [
        (16_384, decisive),
        (20_000, decisive),
        (24_996, decisive),
        (24_998, decisive),
        (25_000, decisive),
        (27_587, decisive),
        (27_588, decisive),
        (27_589, decisive),
        (65_536, over_budget),
    ] {
        let mut terms = Vec::new();
        let domain = balanced(&mut terms, leaves);
        check(&terms, domain, expected);
    }
}

fn polymorphic_identity() -> String {
    let mut identity = definition(1, 8, 9);
    identity["def"]["levelParams"] = json!([2]);
    append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            json!({"il":2,"succ":0}),
            json!({"il":3,"succ":2}),
            json!({"ie":7,"sort":1}),
            binder(8, "forallE", 7, 3),
            binder(9, "lam", 7, 5),
            identity,
            json!({"ie":10,"sort":2}),
        ],
    )
}

#[test]
fn shared_signature_uses_each_universe_instance() {
    for (level, expected) in [(2, ""), (3, "invalid")] {
        let stream = append(
            &polymorphic_identity(),
            &[
                json!({"ie":11,"const":{"name":1,"us":[3]}}),
                app(12, 11, 10),
                app(13, 12, 0),
                json!({"ie":14,"const":{"name":1,"us":[level]}}),
                app(15, 14, 0),
                app(16, 15, 4),
                binder(17, "forallE", 13, 16),
                definition(3, 0, 17),
            ],
        );
        verdict(&stream, expected);
    }
}

#[test]
fn forall_applied_domain_checks_the_whole_spine() {
    for (name, levels, argument, expected) in [
        (1, json!([3]), 0, ""),
        (1, json!([3]), 10, "invalid"),
        (1, json!([3]), 1, "invalid"),
        (1, json!([2]), 0, "invalid"),
        (1, json!([1]), 0, "invalid"),
        (1, json!([]), 0, "invalid"),
        (3, json!([3]), 0, "invalid"),
    ] {
        let prefix = append(
            &polymorphic_identity(),
            &[
                json!({"ie":11,"const":{"name":name,"us":levels}}),
                app(12, 11, 10),
                app(13, 12, argument),
                binder(14, "forallE", 13, 0),
            ],
        );
        let stream = append(&prefix, &[definition(3, 10, 14)]);
        verdict(&stream, expected);
        if expected.is_empty() {
            verdict(&append(&stream, &[json!({"ie":15,"sort":4})]), "malformed");
            verdict(&append(&prefix, &[definition(3, 0, 14)]), "invalid");
        }
    }
}

#[test]
fn forall_does_not_replace_an_applied_domain_by_its_sort() {
    for (body, expected) in [(3, ""), (14, "invalid")] {
        let stream = append(
            &polymorphic_identity(),
            &[
                json!({"ie":11,"const":{"name":1,"us":[3]}}),
                app(12, 11, 10),
                app(13, 12, 0),
                binder(14, "forallE", 1, 3),
                binder(15, "forallE", 13, body),
                definition(3, 0, 15),
            ],
        );
        verdict(&stream, expected);
    }
}

#[test]
fn forall_preserves_applied_heads_under_binders() {
    for (body, expected) in [(14, ""), (0, "invalid"), (15, "invalid")] {
        let stream = append(
            primitives(),
            &[
                binder(7, "forallE", 0, 0),
                binder(8, "lam", 0, 1),
                definition(1, 7, 8),
                binder(9, "forallE", 0, 1),
                binder(10, "lam", 0, 9),
                definition(2, 7, 10),
                json!({"ie":11,"const":{"name":1,"us":[]}}),
                json!({"ie":12,"const":{"name":2,"us":[]}}),
                app(13, 11, 1),
                app(14, 11, 2),
                app(15, 12, 2),
                binder(16, "forallE", 13, body),
                binder(17, "forallE", 0, 16),
                binder(18, "lam", 13, 1),
                binder(19, "lam", 0, 18),
                theorem(3, 17, 19),
            ],
        );
        verdict(&stream, expected);
    }
}

#[test]
fn forall_applied_body_requires_a_sort_after_substitution() {
    let prefix = append(
        &polymorphic_identity(),
        &[
            json!({"ie":11,"const":{"name":1,"us":[2]}}),
            app(12, 11, 0),
            app(13, 12, 1),
            app(14, 12, 0),
        ],
    );
    for (body, expected) in [(13, ""), (14, "invalid"), (12, "invalid")] {
        let stream = append(
            &prefix,
            &[binder(15, "forallE", 0, body), definition(3, 0, 15)],
        );
        verdict(&stream, expected);
    }
    let proof = append(
        &prefix,
        &[
            json!({"ie":15,"const":{"name":1,"us":[0]}}),
            app(16, 15, 2),
            app(17, 16, 1),
            binder(18, "forallE", 1, 17),
            binder(19, "forallE", 0, 18),
            definition(3, 0, 19),
        ],
    );
    assert!(verdict(&proof, "invalid").contains("expected a type"));
}

#[test]
fn arrow_binder_then_quantified_argument() {
    for (codomain, expected) in [(2, ""), (1, "invalid")] {
        let prefix = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                binder(8, "forallE", 2, 7),
                binder(9, "forallE", 3, 8),
                binder(10, "forallE", 0, 9),
                binder(11, "forallE", 1, codomain),
                binder(12, "forallE", 0, 11),
                binder(13, "lam", 0, 2),
                app(14, 13, 12),
                binder(15, "lam", 2, 14),
                binder(16, "lam", 3, 15),
                binder(17, "lam", 0, 16),
            ],
        );
        for declaration in [theorem(1, 10, 17), definition(1, 10, 17)] {
            verdict(&append(&prefix, &[declaration]), expected);
        }
    }
}

#[test]
fn safe_product_definition() {
    let prefix = append(
        primitives(),
        &[
            binder(7, "forallE", 0, 0),
            binder(8, "forallE", 7, 7),
            binder(9, "lam", 7, 1),
            binder(10, "forallE", 7, 0),
        ],
    );
    verdict(&append(&prefix, &[definition(1, 8, 9)]), "");
    verdict(&append(&prefix, &[theorem(1, 8, 9)]), "invalid");
    verdict(&append(&prefix, &[definition(1, 10, 9)]), "invalid");
    verdict(&append(&prefix, &[definition(1, 8, 11)]), "malformed");
    let mut partial = definition(1, 8, 9);
    partial["def"]["safety"] = json!("partial");
    verdict(&append(&prefix, &[partial]), "unsupported");
}

#[test]
fn product_fallback_checks_constant_arguments() {
    let mut source = definition(1, 8, 9);
    source["def"]["levelParams"] = json!([2]);
    let prefix = append(
        primitives(),
        &[
            json!({"il":1,"param":2}),
            binder(7, "forallE", 0, 0),
            binder(8, "forallE", 7, 7),
            binder(9, "lam", 7, 1),
            source,
        ],
    );
    for (name, levels, category, reason) in [
        (1, json!([0]), "", ""),
        (3, json!([0]), "invalid", "unknown constant"),
        (1, json!([]), "invalid", "universe arity mismatch"),
        (1, json!([0, 0]), "invalid", "universe arity mismatch"),
        (1, json!([1]), "invalid", "unbound universe parameter"),
    ] {
        let stream = append(
            &prefix,
            &[
                json!({"ie":10,"const":{"name":name,"us":levels}}),
                definition(3, 8, 10),
            ],
        );
        assert!(verdict(&stream, category).contains(reason));
    }
}

#[test]
fn apply_product_domain() {
    for (argument, category) in [(2, ""), (1, "invalid"), (4, "invalid"), (19, "malformed")] {
        let stream = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                app(8, 7, argument),
                app(9, 8, 1),
                binder(10, "lam", 1, 9),
                binder(11, "lam", 0, 10),
                binder(12, "lam", 4, 11),
                binder(13, "forallE", 4, 4),
                theorem(1, 13, 12),
            ],
        );
        verdict(&stream, category);
    }
}

#[test]
fn product_checks_both_scopes() {
    for (domain, body, category) in [
        (2, 7, ""),
        (1, 7, "invalid"),
        (2, 1, "invalid"),
        (7, 7, "invalid"),
        (2, 8, "invalid"),
        (2, 9, "malformed"),
    ] {
        let stream = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                json!({"ie":8,"bvar":3}),
                binder(9, "forallE", domain, body),
                binder(10, "forallE", 9, 7),
                binder(11, "forallE", 1, 10),
                binder(12, "forallE", 0, 11),
                binder(13, "lam", 9, 2),
                binder(14, "lam", 1, 13),
                binder(15, "lam", 0, 14),
                theorem(1, 12, 15),
            ],
        );
        verdict(&stream, category);
    }
}

#[test]
fn substitution_preserves_outer_proposition() {
    for (target, category) in [(2, ""), (7, "invalid")] {
        let stream = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                json!({"ie":8,"bvar":3}),
                app(9, 8, target),
                app(10, 9, 1),
                binder(11, "lam", 1, 10),
                binder(12, "lam", 0, 11),
                binder(13, "lam", 0, 12),
                binder(14, "lam", 4, 13),
                binder(15, "forallE", 0, 4),
                binder(16, "forallE", 4, 15),
                theorem(1, 16, 14),
            ],
        );
        verdict(&stream, category);
    }
}

#[test]
fn dependent_product_imax() {
    let mut declaration = theorem(1, 19, 24);
    declaration["thm"]["levelParams"] = json!([2, 3]);
    for (join, category) in [("imax", ""), ("max", "invalid")] {
        let stream = append(
            primitives(),
            &[
                json!({"il":1,"param":2}),
                json!({"il":2,"param":3}),
                json!({"il":3,join:[1,2]}),
                json!({"ie":7,"sort":1}),
                json!({"ie":8,"sort":2}),
                json!({"ie":9,"sort":3}),
                json!({"ie":10,"bvar":3}),
                binder(11, "forallE", 9, 0),
                app(12, 2, 1),
                binder(13, "forallE", 9, 12),
                binder(14, "forallE", 10, 10),
                app(15, 2, 14),
                binder(16, "forallE", 13, 15),
                binder(17, "forallE", 11, 16),
                binder(18, "forallE", 8, 17),
                binder(19, "forallE", 7, 18),
                app(20, 1, 14),
                binder(21, "lam", 13, 20),
                binder(22, "lam", 11, 21),
                binder(23, "lam", 8, 22),
                binder(24, "lam", 7, 23),
                declaration.clone(),
            ],
        );
        verdict(&stream, category);
    }
}

#[test]
fn proof_conversion_requires_a_proposition() {
    for (domain, category) in [(0, ""), (7, "invalid")] {
        let stream = append(
            primitives(),
            &[
                json!({"il":1,"succ":0}),
                json!({"ie":7,"sort":1}),
                json!({"ie":8,"bvar":2}),
                app(9, 1, 8),
                app(10, 2, 8),
                binder(11, "forallE", 9, 10),
                binder(12, "forallE", 8, 0),
                binder(13, "forallE", 12, 11),
                binder(14, "forallE", 2, 13),
                binder(15, "forallE", 1, 14),
                binder(16, "forallE", domain, 15),
                binder(17, "lam", 9, 1),
                binder(18, "lam", 12, 17),
                binder(19, "lam", 2, 18),
                binder(20, "lam", 1, 19),
                binder(21, "lam", domain, 20),
                theorem(1, 16, 21),
            ],
        );
        verdict(&stream, category);
    }
}

#[test]
fn repeated_closed_codomain_still_checks_each_argument() {
    let mut records = Vec::new();
    let mut domain = 4;
    for next in 7..=16 {
        records.push(binder(next, "forallE", domain, domain));
        domain = next;
    }
    records.push(binder(17, "forallE", 16, 16));
    records.push(json!({"ie":18,"bvar":2}));
    for (mut argument, category) in [(1, ""), (2, "invalid"), (18, "invalid")] {
        let mut stream = records.clone();
        for next in 19..=30 {
            stream.push(app(next, 2, argument));
            argument = next;
        }
        stream.push(binder(31, "lam", 15, argument));
        stream.push(binder(32, "lam", 16, 31));
        stream.push(theorem(1, 17, 32));
        verdict(&append(primitives(), &stream), category);
    }
}

#[test]
fn product_limits_decline() {
    for depth in [20, 150] {
        let mut records = Vec::new();
        let mut domain = 4;
        for next in 7..7 + depth {
            records.push(binder(
                next,
                "forallE",
                domain,
                if depth == 20 { domain } else { 4 },
            ));
            domain = next;
        }
        records.push(theorem(1, domain, 6));
        assert!(verdict(&append(primitives(), &records), "unsupported").contains("limit"));
    }
}
