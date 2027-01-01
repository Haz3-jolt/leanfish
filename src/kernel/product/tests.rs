use super::*;
use crate::level::LevelId;
use crate::term::NameId;

#[test]
fn unaffected_rewrites_charge_only_the_entry() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let store = &mut checker.store;
    let inner = store.intern(Node::Var(0));
    let outer = store.intern(Node::Var(1));
    let open = store.intern(Node::Lam(inner, outer));
    let prop = store.intern(Node::Sort(0));
    let closed = store.intern(Node::Pi(prop, open));
    store.remaining = 2;
    assert_eq!(store.rewrite(open, Edit::Lift(0)), Ok(open));
    assert_eq!(store.substitute(closed, &[inner]), Ok(closed));
    assert_eq!(store.rewrite(open, Edit::Lift(0)), Err(LIMIT));
    assert!(store.rewrites.is_empty());

    store.remaining = VISITS;
    let lifted = store.rewrite(open, Edit::Lift(1)).unwrap();
    let shifted = store.intern(Node::Var(2));
    assert_eq!(store.nodes[lifted], Node::Lam(outer, shifted));
    let huge = store.intern(Node::Var(usize::MAX));
    assert_eq!(store.rewrite(huge, Edit::Lift(1)), Err(LIMIT));
    let mut deep = huge;
    for _ in 0..=DEPTH {
        deep = store.intern(Node::Pi(prop, deep));
    }
    assert_eq!(store.rewrite(deep, Edit::Lift(1)), Err(LIMIT));
}

#[test]
fn rewrite_hits_require_the_same_root_and_single_edit() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let store = &mut checker.store;
    let [inner, outer, shifted] = [0, 1, 2].map(|index| store.intern(Node::Var(index)));
    let pair = store.intern(Node::App(inner, outer));
    store.remaining = 2;
    assert_eq!(store.substitute(pair, &[outer]), Err(LIMIT));
    assert!(store.rewrites.is_empty());
    store.remaining = VISITS;
    let result = store.substitute(pair, &[outer]).unwrap();
    assert_eq!(store.nodes[result], Node::App(outer, inner));
    let nested = store.intern(Node::Lam(inner, pair));
    let body = store.intern(Node::App(inner, shifted));
    let changed = store.substitute(nested, &[outer]).unwrap();
    assert_eq!(store.nodes[changed], Node::Lam(outer, body));
    let changed = store.substitute(pair, &[inner]).unwrap();
    assert_eq!(store.nodes[changed], Node::App(inner, inner));
    let lifted = store.rewrite(pair, Edit::Lift(1)).unwrap();
    assert_eq!(store.nodes[lifted], Node::App(outer, shifted));
    let entries = store.rewrites.len();
    assert_eq!(store.substitute(pair, &[outer, inner]), Ok(pair));
    assert_eq!(store.rewrites.len(), entries);
    store.remaining = 2;
    assert_eq!(store.rewrite(pair, Edit::Lift(1)), Ok(lifted));
    assert_eq!(store.substitute(pair, &[outer]), Ok(result));
    assert_eq!(store.substitute(pair, &[outer]), Err(LIMIT));
}

#[test]
fn repeated_substitution_rechecks_the_argument_in_context() {
    let mut arena = Arena::default();
    let argument = arena.push(0, Expr::BVar(0)).unwrap();
    let function = arena.push(1, Expr::BVar(1)).unwrap();
    let application = arena.push(2, Expr::App { function, argument }).unwrap();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let prop = checker.store.intern(Node::Sort(0));
    let inner = checker.store.intern(Node::Var(0));
    let outer = checker.store.intern(Node::Var(1));
    let body = checker.store.intern(Node::Pi(inner, outer));
    let identity = checker.store.intern(Node::Pi(prop, body));
    checker.context.extend([identity, prop]);
    let cold = checker.store.remaining;
    let first = checker.infer(application, DEPTH).unwrap();
    assert_eq!(first.1, body);
    assert_eq!(cold - checker.store.remaining, 10);
    let before = checker.store.remaining;
    assert_eq!(checker.infer(application, 0), Err(LIMIT));
    assert_eq!(before - checker.store.remaining, 1);
    let before = checker.store.remaining;
    assert_eq!(checker.infer(application, DEPTH), Ok(first));
    assert_eq!(before - checker.store.remaining, 6);
    checker.context[1] = identity;
    assert_eq!(
        checker.infer(application, DEPTH),
        Err(Invalid("product type mismatch"))
    );
    checker.context.pop();
    assert_eq!(
        checker.infer(application, DEPTH),
        Err(Invalid("unbound variable"))
    );
}

#[test]
fn fused_lowering_and_inference_cost_one_visit() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.store.remaining = 2;
    let (term, _) = checker.infer(prop, DEPTH).unwrap();
    assert_eq!(checker.store.remaining, 1);
    assert_eq!(checker.infer(prop, DEPTH).unwrap().0, term);
    assert_eq!(checker.infer(prop, DEPTH), Err(LIMIT));
    assert_eq!(
        checker.store.lower(&mut checker.scope, prop, DEPTH, None),
        Err(LIMIT)
    );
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
fn flat_lambdas_restore_the_prefix_and_keep_nested_depth_bounded() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let mut valid = arena.push(1, Expr::BVar(0)).unwrap();
    let mut invalid = arena.push(2, Expr::BVar(DEPTH + 1)).unwrap();
    let mut nested = prop;
    for index in 0..DEPTH as u32 {
        let next = 3 + 3 * index;
        let lambda = |body| Expr::Lam { domain: prop, body };
        valid = arena.push(next, lambda(valid)).unwrap();
        invalid = arena.push(next + 1, lambda(invalid)).unwrap();
        nested = arena
            .push(
                next + 2,
                Expr::Lam {
                    domain: nested,
                    body: prop,
                },
            )
            .unwrap();
    }
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.push_type(prop).unwrap();
    let prefix = checker.context.clone();
    let (term, _) = checker.infer(valid, DEPTH).unwrap();
    assert_eq!(checker.context, prefix);
    assert_eq!(
        checker.store.lower(&mut checker.scope, valid, DEPTH, None),
        Ok(term)
    );
    assert_eq!(
        checker.infer(invalid, DEPTH),
        Err(Invalid("unbound variable"))
    );
    assert_eq!(checker.context, prefix);
    assert_eq!(checker.infer(nested, DEPTH), Err(LIMIT));
    assert_eq!(checker.context, prefix);
    checker.store.remaining = DEPTH;
    assert_eq!(checker.infer(valid, DEPTH), Err(LIMIT));
    assert_eq!(checker.context, prefix);
}

#[test]
fn spine_substitution_lifts_open_arguments_without_capturing_local_binders() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let store = &mut checker.store;
    let [local, newest, oldest, outer] = [0, 1, 2, 3].map(|index| store.intern(Node::Var(index)));
    let body = store.intern(Node::App(oldest, newest));
    let body = store.intern(Node::App(body, local));
    let body = store.intern(Node::App(body, outer));
    let product = store.intern(Node::Pi(newest, body));
    let applied = store.substitute(product, &[local, newest]).unwrap();
    let expected = store.intern(Node::App(newest, oldest));
    let expected = store.intern(Node::App(expected, local));
    let expected = store.intern(Node::App(expected, newest));
    assert_eq!(store.nodes[applied], Node::Pi(local, expected));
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
    checker
        .store
        .lower(&mut checker.scope, projection, DEPTH, None)
        .unwrap();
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
    let same_sort = checker.infer(equivalent, DEPTH).unwrap();
    assert_ne!(same_sort.0, initial.0);
    assert_eq!(same_sort.1, initial.1);
    assert_eq!(checker.declared_types[&name].types.len(), 1);
    assert!(checker.store.aliases.is_empty());
    let changed = checker.infer(different, DEPTH).unwrap();
    assert_eq!(checker.declared_types[&name].types.len(), 2);
    assert_ne!(changed.0, initial.0);
    assert_ne!(changed.1, initial.1);
    checker.compare(changed.0, initial.1, DEPTH).unwrap();
    assert_eq!(checker.store.aliases[&name].sorts.len(), 1);
    checker.compare(initial.0, same_sort.0, DEPTH).unwrap();
    assert_eq!(checker.store.aliases[&name].sorts.len(), 2);
    assert_eq!(
        checker.compare(initial.0, changed.0, DEPTH),
        Err(Invalid("product type mismatch"))
    );
    assert_eq!(checker.store.aliases[&name].sorts.len(), 2);
    let reordered = checker.infer(permuted, DEPTH).unwrap();
    assert_ne!(reordered.0, changed.0);
    assert_eq!(reordered.1, changed.1);
    checker.compare(reordered.0, changed.0, DEPTH).unwrap();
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
        checker.compare(left, right, DEPTH),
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
    let signature = &declarations[&name];
    let levels = checker
        .store
        .instance(&mut checker.scope, &[zero, zero, one, zero])
        .unwrap();
    let telescope = checker
        .store
        .instantiate_signature(&mut checker.scope, signature, signature.ty, levels)
        .unwrap();
    let initial = checker.infer(first, DEPTH).unwrap();
    assert_eq!(initial.1, telescope);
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
    assert!(checker.store.aliases.is_empty());
    assert_eq!(checker.ensure_sort(valid), checker.scope.sort(one));
    assert_eq!(
        checker.ensure_sort(invalid),
        Err(Invalid("product type mismatch"))
    );
    let (expected, _) = checker.infer(explicit, DEPTH).unwrap();
    checker.compare(higher_ty, expected, DEPTH).unwrap();
    assert_eq!(
        checker.compare(lower_ty, expected, DEPTH),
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
    let alias = Node::Definition(NameId(1), 0);
    let rigid = Node::Const(NameId(2), 0);
    assert_eq!(alias.universe(), Err(CONVERSION));
    let mut arguments = Vec::new();
    assert_eq!(
        alias.application(0, 0, &mut arguments, |_, _, _| Err(LIMIT)),
        Err(CONVERSION)
    );
    assert_eq!(rigid.universe(), Err(Invalid("expected a type")));
    assert_eq!(
        rigid.application(0, 0, &mut arguments, |_, _, _| Err(LIMIT)),
        Err(Invalid("expected a function"))
    );
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let left = checker.store.intern(alias);
    let right = checker.store.intern(rigid);
    assert_eq!(checker.compare(left, right, DEPTH), Err(CONVERSION));
    assert_eq!(checker.compare(right, left, DEPTH), Err(CONVERSION));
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
