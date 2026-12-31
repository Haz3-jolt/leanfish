use super::*;

const FIRST: &str = include_str!("../fixtures/beta.ndjson");

#[test]
fn nested_head() {
    verdict(FIRST, "");
}

#[test]
fn capture_changes_the_goal() {
    let captured = FIRST.replace(r#""type":2"#, r#""type":1"#);
    assert!(verdict(&captured, "invalid").contains("proof type mismatch"));
}

#[test]
fn unused_operands_still_require_typing() {
    for (argument, category, reason) in [
        (2, "", ""),
        (1, "invalid", "argument type mismatch"),
        (0, "invalid", "argument type mismatch"),
        (7, "invalid", "unbound variable"),
        (4, "unsupported", "product as a term"),
    ] {
        let stream = append(
            primitives(),
            &[
                json!({"ie":7,"bvar":2}),
                binder(8, "lam", 0, 7),
                app(9, 8, argument),
                binder(10, "forallE", 1, 9),
                binder(11, "forallE", 0, 10),
                theorem(1, 11, 6),
            ],
        );
        assert!(verdict(&stream, category).contains(reason));
    }
}

#[test]
fn computed_domains_and_arguments() {
    let types = append(
        primitives(),
        &[
            binder(7, "lam", 0, 1),
            app(8, 7, 1),
            binder(9, "forallE", 8, 2),
            binder(10, "forallE", 0, 9),
            binder(11, "lam", 8, 1),
            binder(12, "lam", 0, 11),
            app(13, 7, 2),
            app(14, 6, 13),
            app(15, 14, 1),
            binder(16, "lam", 1, 15),
            binder(17, "lam", 0, 16),
        ],
    );
    for (ty, proof) in [(10, 6), (4, 12), (10, 12), (4, 17)] {
        verdict(&append(&types, &[theorem(1, ty, proof)]), "");
    }
}

#[test]
fn computed_sort_is_a_domain_not_a_goal() {
    let stream = append(
        primitives(),
        &[
            json!({"il":1,"succ":0}),
            json!({"ie":7,"sort":1}),
            binder(8, "lam", 7, 1),
            app(9, 8, 0),
            binder(10, "forallE", 9, 3),
            binder(11, "lam", 9, 5),
        ],
    );
    verdict(&append(&stream, &[theorem(1, 10, 11)]), "");
    verdict(&append(&stream, &[theorem(1, 9, 6)]), "invalid");
}

#[test]
fn a_proof_or_partial_application_is_not_a_domain() {
    for domain in [7, 8] {
        let stream = append(
            primitives(),
            &[
                app(7, 6, 2),
                app(8, 7, 1),
                binder(9, "lam", domain, 1),
                binder(10, "lam", 1, 9),
                binder(11, "lam", 0, 10),
                theorem(1, 4, 11),
            ],
        );
        assert!(verdict(&stream, "invalid").contains("term used as a type"));
    }
}

#[test]
fn deeply_nested_annotations_use_frames() {
    let mut records = vec![json!({"ie":7,"bvar":2})];
    let mut domain = 2;
    for index in (8..8200).step_by(2) {
        records.push(binder(index, "lam", domain, 7));
        records.push(app(index + 1, index, 1));
        domain = index + 1;
    }
    records.extend([
        binder(8200, "forallE", 1, domain),
        binder(8201, "forallE", 0, 8200),
        theorem(1, 8201, 6),
    ]);
    verdict(&append(primitives(), &records), "");
}

#[test]
fn shared_redex_work_is_bounded() {
    let mut records = vec![binder(7, "lam", 0, 2), binder(8, "lam", 0, 7)];
    let mut head = 2;
    for index in (9..49).step_by(2) {
        records.push(app(index, 8, head));
        records.push(app(index + 1, index, head));
        head = index + 1;
    }
    records.extend([
        binder(49, "forallE", 1, head),
        binder(50, "forallE", 0, 49),
        theorem(1, 50, 6),
    ]);
    assert!(verdict(&append(primitives(), &records), "unsupported").contains("limit"));
}
