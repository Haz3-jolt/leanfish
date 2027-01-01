use super::*;
use crate::level::LevelId;
use crate::term::NameId;

#[test]
fn initial_lowering_pays_for_one_inference_per_visit() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.remaining = 2;
    let term = checker.lower(prop, DEPTH).unwrap();
    assert_eq!(checker.remaining, 1);
    checker.infer(term, DEPTH).unwrap();
    checker.infer(term, DEPTH).unwrap();
    assert_eq!(checker.infer(term, DEPTH), Err(LIMIT));
    assert_eq!(checker.lower(prop, DEPTH), Err(LIMIT));
}

#[test]
fn wide_product_rechecks_open_domains_and_restores_the_prefix() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let recent = arena.push(1, Expr::BVar(0)).unwrap();
    let previous = arena.push(2, Expr::BVar(1)).unwrap();
    let mut next = 3;
    let mut product = |domain, body| {
        let id = arena.push(next, Expr::Pi { domain, body }).unwrap();
        next += 1;
        id
    };
    let [valid, invalid] = [previous, recent].map(|last| {
        let tail = product(last, prop);
        let mut body = product(recent, tail);
        for _ in 0..DEPTH {
            body = product(prop, body);
        }
        body
    });
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.push_type(prop).unwrap();
    let prefix = checker.context.clone();
    assert_eq!(
        checker.ensure_sort(invalid),
        Err(Invalid("expected a type"))
    );
    assert_eq!(checker.context, prefix);
    checker.ensure_sort(valid).unwrap();
    assert_eq!(checker.context, prefix);
}

#[test]
fn lowering_does_not_authorize_a_projection() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let projection = arena
        .push_pending(
            1,
            Expr::Proj {
                owner: NameId(1),
                index: 0,
                receiver: prop,
            },
        )
        .unwrap();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.lower(projection, DEPTH).unwrap();
    checker.ensure_sort(prop).unwrap();
    assert_eq!(
        arena.check_pending(),
        Err(Unsupported("unchecked projection"))
    );
    assert!(matches!(
        checker.ensure_sort(projection),
        Err(Unsupported(_))
    ));
    checker.ensure_sort(prop).unwrap();
    assert_eq!(
        arena.check_pending(),
        Err(Unsupported("unchecked projection"))
    );
}

#[test]
fn definition_mode_still_checks_the_entire_type() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let variable = arena.push(1, Expr::BVar(0)).unwrap();
    let arrow = arena
        .push(
            2,
            Expr::Pi {
                domain: prop,
                body: prop,
            },
        )
        .unwrap();
    let ty = arena
        .push(
            3,
            Expr::Pi {
                domain: arrow,
                body: arrow,
            },
        )
        .unwrap();
    let value = arena
        .push(
            4,
            Expr::Lam {
                domain: arrow,
                body: variable,
            },
        )
        .unwrap();
    let mut declaration = Theorem {
        name: NameId(1),
        params: Vec::new(),
        ty,
        value,
    };
    let declarations = Declarations::new();
    check(&arena, &declaration, &declarations, false).unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, true),
        Err(Invalid("expected a proposition"))
    );
    declaration.ty = arena
        .push(
            5,
            Expr::Pi {
                domain: arrow,
                body: prop,
            },
        )
        .unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, false),
        Err(Invalid("product type mismatch"))
    );
    declaration.value = arena
        .push(
            6,
            Expr::Const {
                name: NameId(2),
                levels: Box::new([]),
            },
        )
        .unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, false),
        Err(Invalid("unknown constant"))
    );
}
