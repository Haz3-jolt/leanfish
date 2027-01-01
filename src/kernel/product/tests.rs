use super::*;
use crate::level::LevelId;
use crate::term::NameId;

#[test]
fn sort_alias_reuse_tracks_the_instantiated_body() {
    use crate::level::Level;
    use crate::term::Signature;

    let mut arena = Arena::default();
    let zero = LevelId::ZERO;
    let one = arena.levels.push(1, Level::Succ(zero)).unwrap();
    let same = arena.levels.push(2, Level::Max(zero, zero)).unwrap();
    let param = arena.levels.push(3, Level::Param(NameId(3))).unwrap();
    let successor = arena.levels.push(4, Level::Succ(param)).unwrap();
    let name = NameId(1);
    let alias = Signature {
        name,
        params: vec![NameId(2), NameId(3)],
        ty: arena.push(0, Expr::Sort(successor)).unwrap(),
        body: Some(arena.push(1, Expr::Sort(param)).unwrap()),
        inductive: None,
        recursor: None,
    };
    let declarations = Declarations::from([(name, alias)]);
    let mut instance = |index, levels| arena.push(index, Expr::Const { name, levels }).unwrap();
    let first = instance(2, Box::new([zero, zero]));
    let equivalent = instance(3, Box::new([one, same]));
    let different = instance(4, Box::new([one, one]));
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let initial = checker.infer(first, DEPTH).unwrap();
    assert_eq!(checker.infer(equivalent, DEPTH).unwrap(), initial);
    assert_eq!(checker.store.aliases[&name].sorts.len(), 1);
    let changed = checker.infer(different, DEPTH).unwrap();
    assert_ne!(changed.0, initial.0);
    assert_ne!(changed.1, initial.1);
}

#[test]
fn equivalent_sorts_share_only_the_domain_visit() {
    let mut arena = Arena::default();
    let zero = LevelId::ZERO;
    let alias = arena
        .levels
        .push(1, crate::level::Level::Max(zero, zero))
        .unwrap();
    let prop = arena.push(0, Expr::Sort(zero)).unwrap();
    let other = arena.push(1, Expr::Sort(alias)).unwrap();
    let mut body = prop;
    for (index, domain) in [(2, prop), (3, other)] {
        body = arena.push(index, Expr::Pi { domain, body }).unwrap();
    }
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.store.remaining = 3;
    assert_eq!(checker.ensure_sort(body), Err(LIMIT));
    checker.store.remaining = 4;
    checker.ensure_sort(body).unwrap();
    assert_eq!(checker.store.remaining, 0);

    checker.store.remaining = 1;
    checker
        .push_telescope(&[prop, other], &[other, prop])
        .unwrap();
    assert_eq!(checker.context[0], checker.context[1]);
    assert_eq!(checker.context.len(), 2);
    assert_eq!(checker.push_type(prop), Err(LIMIT));
}

#[test]
fn repeated_domains_still_check_each_binder_in_context() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let variable = arena.push(1, Expr::BVar(0)).unwrap();
    let mut body = prop;
    for (index, domain) in [variable, variable, prop, prop].into_iter().enumerate() {
        body = arena
            .push(index as u32 + 2, Expr::Pi { domain, body })
            .unwrap();
    }
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    assert_eq!(checker.ensure_sort(body), Err(Invalid("expected a type")));
    assert!(checker.context.is_empty());
    let domains = [prop, prop, variable, variable];
    assert_eq!(
        checker.push_telescope(&domains, &domains),
        Err(Invalid("expected a type"))
    );
}

#[test]
fn unresolved_definitions_require_conversion() {
    let alias = Node::Definition(1, 0);
    let rigid = Node::Const(2, 0);
    assert_eq!(alias.universe(), Err(CONVERSION));
    assert_eq!(alias.application(0, 0, |_, _| LIMIT), Err(CONVERSION));
    assert_eq!(rigid.universe(), Err(Invalid("expected a type")));
    assert_eq!(
        rigid.application(0, 0, |_, _| LIMIT),
        Err(Invalid("expected a function"))
    );
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let left = checker.store.intern(alias);
    let right = checker.store.intern(rigid);
    assert_eq!(checker.store.mismatch(left, right), CONVERSION);
    assert_eq!(checker.store.mismatch(right, left), CONVERSION);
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
