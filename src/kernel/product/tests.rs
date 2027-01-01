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
    let reversed = Signature {
        name: NameId(4),
        params: vec![NameId(3), NameId(2)],
        ty: alias.ty,
        body: alias.body,
        inductive: None,
        recursor: None,
    };
    let declarations = Declarations::from([(name, alias), (reversed.name, reversed)]);
    let mut instance = |index, levels| arena.push(index, Expr::Const { name, levels }).unwrap();
    let first = instance(2, Box::new([zero, zero]));
    let equivalent = instance(3, Box::new([one, same]));
    let different = instance(4, Box::new([one, one]));
    let permuted = arena
        .push(
            5,
            Expr::Const {
                name: NameId(4),
                levels: Box::new([one, same]),
            },
        )
        .unwrap();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let initial = checker.infer(first, DEPTH).unwrap();
    assert_eq!(checker.infer(equivalent, DEPTH).unwrap(), initial);
    assert_eq!(checker.declared_types[&name].types.len(), 1);
    assert_eq!(checker.store.aliases[&name].sorts.len(), 1);
    assert_eq!(checker.store.deferred[0].result, None);
    let changed = checker.infer(different, DEPTH).unwrap();
    assert_eq!(checker.declared_types[&name].types.len(), 2);
    assert_ne!(changed.0, initial.0);
    assert_ne!(changed.1, initial.1);
    checker
        .store
        .compare(&mut checker.scope, changed.0, initial.1)
        .unwrap();
    assert_eq!(checker.store.deferred[0].result, None);
    assert_eq!(
        checker
            .store
            .compare(&mut checker.scope, initial.0, changed.0),
        Err(Invalid("product type mismatch"))
    );
    assert_eq!(checker.store.deferred[0].result, Some(0));
    let reordered = checker.infer(permuted, DEPTH).unwrap();
    assert_ne!(reordered.0, changed.0);
    assert_eq!(reordered.1, changed.1);
    checker
        .store
        .compare(&mut checker.scope, reordered.0, changed.0)
        .unwrap();
}

#[test]
fn sharing_a_declared_sort_does_not_identify_rigid_constants() {
    use crate::level::Level;
    use crate::term::Signature;

    let mut arena = Arena::default();
    let zero = LevelId::ZERO;
    let one = arena.levels.push(1, Level::Succ(zero)).unwrap();
    let name = NameId(1);
    let signature = Signature {
        name,
        params: vec![NameId(2)],
        ty: arena.push(0, Expr::Sort(one)).unwrap(),
        body: None,
        inductive: None,
        recursor: None,
    };
    let declarations = Declarations::from([(name, signature)]);
    let instance = |level| Expr::Const {
        name,
        levels: Box::new([level]),
    };
    let first = arena.push(1, instance(zero)).unwrap();
    let second = arena.push(2, instance(one)).unwrap();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let (left, left_ty) = checker.infer(first, DEPTH).unwrap();
    let (right, right_ty) = checker.infer(second, DEPTH).unwrap();
    assert_eq!(left_ty, right_ty);
    assert_eq!(checker.declared_types[&name].types.len(), 1);
    assert_eq!(
        checker.store.compare(&mut checker.scope, left, right),
        Err(Invalid("product type mismatch"))
    );
}

#[test]
fn product_signature_tracks_domain_and_initially_discarded_result_slots() {
    use crate::level::Level;
    use crate::term::Signature;

    let mut arena = Arena::default();
    let zero = LevelId::ZERO;
    let one = arena.levels.push(1, Level::Succ(zero)).unwrap();
    let two = arena.levels.push(2, Level::Succ(one)).unwrap();
    let params = vec![NameId(2), NameId(3), NameId(4), NameId(5)];
    let domain_level = arena.levels.push(3, Level::Param(params[2])).unwrap();
    let left = arena.levels.push(4, Level::Param(params[0])).unwrap();
    let right = arena.levels.push(5, Level::Param(params[3])).unwrap();
    let result = arena.levels.push(6, Level::IMax(left, right)).unwrap();
    let domain = arena.push(0, Expr::Sort(domain_level)).unwrap();
    let body = arena.push(1, Expr::Sort(result)).unwrap();
    let name = NameId(1);
    let signature = Signature {
        name,
        params,
        ty: arena.push(2, Expr::Pi { domain, body }).unwrap(),
        body: None,
        inductive: None,
        recursor: None,
    };
    let mut instance = |index, levels| arena.push(index, Expr::Const { name, levels }).unwrap();
    let first = instance(3, Box::new([zero, zero, one, zero]));
    let unused = instance(4, Box::new([zero, one, one, zero]));
    let changed_domain = instance(5, Box::new([zero, zero, two, zero]));
    let live = instance(6, Box::new([zero, zero, one, one]));
    let changed_result = instance(7, Box::new([two, zero, one, one]));
    let declarations = Declarations::from([(name, signature)]);
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let initial = checker.infer(first, DEPTH).unwrap();
    let shared = checker.infer(unused, DEPTH).unwrap();
    assert_ne!(initial.0, shared.0);
    assert_eq!(initial.1, shared.1);
    assert_eq!(checker.declared_types[&name].types.len(), 1);
    assert_ne!(checker.infer(changed_domain, DEPTH).unwrap().1, initial.1);
    let live = checker.infer(live, DEPTH).unwrap().1;
    assert_ne!(live, initial.1);
    assert_ne!(checker.infer(changed_result, DEPTH).unwrap().1, live);
}

#[test]
fn deferred_alias_in_a_signature_keeps_the_callers_universe() {
    use crate::level::Level;
    use crate::term::Signature;

    let mut arena = Arena::default();
    let zero = LevelId::ZERO;
    let one = arena.levels.push(1, Level::Succ(zero)).unwrap();
    let formal = NameId(3);
    let param = arena.levels.push(2, Level::Param(formal)).unwrap();
    let successor = arena.levels.push(3, Level::Succ(param)).unwrap();
    let alias = Signature {
        name: NameId(1),
        params: vec![formal],
        ty: arena.push(0, Expr::Sort(successor)).unwrap(),
        body: Some(arena.push(1, Expr::Sort(param)).unwrap()),
        inductive: None,
        recursor: None,
    };
    let instance = |name, level| Expr::Const {
        name,
        levels: Box::new([level]),
    };
    let domain = arena.push(2, instance(alias.name, param)).unwrap();
    let arrow = |domain| Expr::Pi {
        domain,
        body: domain,
    };
    let function = Signature {
        name: NameId(2),
        params: vec![formal],
        ty: arena.push(3, arrow(domain)).unwrap(),
        body: None,
        inductive: None,
        recursor: None,
    };
    let higher = arena.push(4, instance(function.name, one)).unwrap();
    let lower = arena.push(5, instance(function.name, zero)).unwrap();
    let prop = arena.push(6, Expr::Sort(zero)).unwrap();
    let apply = |function| Expr::App {
        function,
        argument: prop,
    };
    let valid = arena.push(7, apply(higher)).unwrap();
    let invalid = arena.push(8, apply(lower)).unwrap();
    let universe = arena.push(9, Expr::Sort(one)).unwrap();
    let explicit = arena.push(10, arrow(universe)).unwrap();
    let declarations = Declarations::from([(alias.name, alias), (function.name, function)]);
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let (_, higher_ty) = checker.infer(higher, DEPTH).unwrap();
    let (_, lower_ty) = checker.infer(lower, DEPTH).unwrap();
    assert!(
        checker
            .store
            .deferred
            .iter()
            .all(|sort| sort.result.is_none())
    );
    assert_eq!(checker.ensure_sort(valid), checker.scope.sort(one));
    assert_eq!(
        checker.ensure_sort(invalid),
        Err(Invalid("product type mismatch"))
    );
    let (expected, _) = checker.infer(explicit, DEPTH).unwrap();
    checker
        .store
        .compare(&mut checker.scope, higher_ty, expected)
        .unwrap();
    assert_eq!(
        checker
            .store
            .compare(&mut checker.scope, lower_ty, expected),
        Err(Invalid("product type mismatch"))
    );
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
    assert_eq!(alias.application(0, 0, |_, _| Err(LIMIT)), Err(CONVERSION));
    assert_eq!(rigid.universe(), Err(Invalid("expected a type")));
    assert_eq!(
        rigid.application(0, 0, |_, _| Err(LIMIT)),
        Err(Invalid("expected a function"))
    );
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let left = checker.store.intern(alias);
    let right = checker.store.intern(rigid);
    assert_eq!(
        checker.store.compare(&mut checker.scope, left, right),
        Err(CONVERSION)
    );
    assert_eq!(
        checker.store.compare(&mut checker.scope, right, left),
        Err(CONVERSION)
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
