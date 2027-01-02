use super::*;
use crate::Declarations;
use crate::kernel::product::DEPTH;
use crate::level::LevelId;
use crate::term::{Arena, ConstructorInfo, Expr, ExprId, Signature};

fn signature(name: NameId, ty: ExprId) -> Signature {
    Signature {
        name,
        ty,
        params: Vec::new(),
        recursor: None,
        inductive: None,
        body: None,
    }
}

#[test]
fn local_predecessors_share_ids_and_pay_for_each_borrow() {
    let mut arena = Arena::default();
    let start = arena.naturals.intern(b"10000000001", 0).unwrap();
    let end = arena.naturals.intern(b"9999999999", 0).unwrap();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.store.remaining = 33;
    let middle = checker.large_predecessor(start).unwrap();
    assert_eq!(checker.large_predecessor(start), Ok(middle));
    let Magnitude::Interned(id) = middle else {
        panic!()
    };
    assert_ne!(id, start);
    assert_ne!(id, end);
    assert_eq!(checker.large_predecessor(id), Ok(Magnitude::Interned(end)));
    assert_eq!(checker.store.remaining, 0);
    assert_eq!(checker.large_predecessor(start), Err(super::super::LIMIT));
}

#[test]
fn opacity_and_resource_failure_are_not_conversion() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let name = NameId(1);
    let reference = arena
        .push(
            1,
            Expr::Const {
                name,
                levels: Box::new([]),
            },
        )
        .unwrap();
    let mut declarations = Declarations::from([(name, signature(name, prop))]);
    for body in [None, Some(prop), Some(reference)] {
        declarations.get_mut(&name).unwrap().body = body;
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let constant = checker
            .store
            .lower(&mut checker.scope, reference, DEPTH, None)
            .unwrap();
        let sort = checker
            .store
            .lower(&mut checker.scope, prop, DEPTH, None)
            .unwrap();
        if body == Some(reference) {
            assert!(matches!(
                checker.defeq(constant, sort, 8),
                Err(Unsupported(_))
            ));
        } else {
            assert_eq!(checker.defeq(constant, sort, 8), Ok(body.is_some()));
        }
        assert!(matches!(checker.defeq(sort, sort, 0), Err(Unsupported(_))));
        checker.store.remaining = 0;
        assert!(matches!(checker.whnf(sort, DEPTH), Err(Unsupported(_))));
    }
}

#[test]
fn scoped_product_resource_bounds() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let prop = checker.store.intern(Node::Sort(0));
    let universe = checker.infer(prop, DEPTH).unwrap().1;
    let mut term = prop;
    for _ in 0..=DEPTH {
        term = checker.store.intern(Node::Let(universe, prop, term));
    }
    let cost = 2 * (DEPTH + 1) + 2;
    checker.store.remaining = 2 * cost - 1;
    assert_eq!(checker.whnf(term, 1), Ok(prop));
    assert_eq!(checker.store.remaining, cost - 1);
    assert_eq!(checker.whnf(term, 1), Err(super::super::LIMIT));
    assert_eq!(checker.store.remaining, 0);
    checker.store.remaining = cost;
    assert_eq!(checker.whnf(term, 0), Err(super::super::LIMIT));
}

#[test]
fn beta_under_lambdas_never_captures() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    for depth in 1..=12 {
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let prop = checker.store.intern(Node::Sort(0));
        checker.context.push(prop);
        let outer = checker.store.intern(Node::Var(0));
        let mut body = checker.store.intern(Node::Var(depth));
        let mut captured = outer;
        for _ in 0..depth {
            body = checker.store.intern(Node::Lam(prop, body));
            captured = checker.store.intern(Node::Lam(prop, captured));
        }
        let function = checker.store.intern(Node::Lam(prop, body));
        let call = checker.store.intern(Node::App(function, outer));
        checker.infer(call, DEPTH).unwrap();
        assert_eq!(checker.defeq(call, body, DEPTH), Ok(true));
        assert_eq!(checker.defeq(captured, call, DEPTH), Ok(false));
        assert_eq!(checker.context, [prop]);
    }
}

#[test]
fn typed_comparison_does_not_reuse_a_shadowed_context() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let prop = checker.store.intern(Node::Sort(0));
    let data = checker.infer(prop, DEPTH).unwrap().1;
    let recent = checker.store.intern(Node::Var(0));
    let earlier = checker.store.intern(Node::Var(1));
    for (sort, equal) in [(prop, true), (data, false), (prop, true)] {
        checker.context = vec![sort, recent, earlier];
        assert_eq!(checker.defeq(earlier, recent, DEPTH), Ok(equal));
    }
    checker.context.clear();
    assert!(checker.defeq(earlier, recent, DEPTH).is_err());
}

#[test]
fn uniqueness_requires_verified_eta_even_under_a_product() {
    let mut arena = Arena::default();
    let level = arena
        .levels
        .push(1, crate::level::Level::Succ(LevelId::ZERO))
        .unwrap();
    let universe = arena.push(0, Expr::Sort(level)).unwrap();
    let owner = NameId(1);
    let constructor = NameId(2);
    let ty = arena
        .push(
            1,
            Expr::Const {
                name: owner,
                levels: Box::new([]),
            },
        )
        .unwrap();
    for (eta, indexed, expected) in [
        (true, false, true),
        (false, false, false),
        (true, true, false),
    ] {
        let mut family = signature(owner, universe);
        family.inductive = Some(Box::new(InductiveInfo {
            family: owner,
            num_params: 0,
            num_indices: usize::from(indexed),
            num_minors: 1,
            num_motives: 1,
            has_projections: true,
            has_eta: eta,
            k: false,
            constructors: vec![ConstructorInfo {
                name: constructor,
                num_fields: 0,
                rhs: None,
            }],
        }));
        let declarations =
            Declarations::from([(owner, family), (constructor, signature(constructor, ty))]);
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let singleton = checker
            .store
            .lower(&mut checker.scope, ty, DEPTH, None)
            .unwrap();
        let prop = checker.store.intern(Node::Sort(0));
        let function = checker.store.intern(Node::Pi(prop, singleton));
        let first = checker.store.intern(Node::Var(1));
        let second = checker.store.intern(Node::Var(0));
        for domain in [singleton, function] {
            checker.context = vec![domain, domain];
            assert_eq!(checker.defeq(first, second, DEPTH), Ok(expected));
            assert_eq!(checker.context, [domain, domain]);
        }
    }
}

#[test]
fn two_field_projection_uses_the_checked_parameter_offset() {
    let export = include_str!("../../../../tests/fixtures/prod-snd.ndjson");
    let mut arena = Arena::default();
    let mut declarations = Declarations::new();
    let mut decoder = crate::export::Decoder::new(export.as_bytes());
    while let Some(record) = decoder.next_record(&mut arena, &declarations).unwrap() {
        if let crate::export::Record::Structure(group) = record {
            group.publish(&mut declarations).unwrap();
            break;
        }
    }
    let owner = NameId(1);
    let constructor = NameId(6);
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let levels = checker
        .store
        .instance(&mut checker.scope, &[LevelId::ZERO; 2])
        .unwrap();
    let head = checker.store.intern(Node::Const(constructor, levels));
    let prop = checker.store.intern(Node::Sort(0));
    let universe = checker.infer(prop, DEPTH).unwrap().1;
    let recent = checker.store.intern(Node::Var(0));
    checker.context = vec![universe, recent, prop];
    let other_type = checker.store.intern(Node::Var(2));
    let other = checker.store.intern(Node::Var(1));
    let pair = checker
        .apply_all(head, &[prop, other_type, recent, other])
        .unwrap();
    let pair_type = checker.infer(pair, DEPTH).unwrap().1;
    let wrapped = checker.store.intern(Node::Let(pair_type, pair, recent));
    for (index, value, ty) in [(0, recent, prop), (1, other, other_type)] {
        let projection = checker.store.intern(Node::Proj(owner, index, wrapped));
        assert_eq!(checker.whnf(projection, 1), Err(super::super::LIMIT));
        assert_eq!(checker.whnf(projection, 2), Ok(value));
        assert_eq!(checker.infer(projection, DEPTH).map(|(_, ty)| ty), Ok(ty));
        assert_eq!(checker.defeq(projection, value, DEPTH), Ok(true));
        let wrong = if index == 0 { other_type } else { prop };
        assert_eq!(checker.defeq(ty, wrong, DEPTH), Ok(false));
    }
    let forged = checker
        .apply_all(head, &[prop, other_type, other, other])
        .unwrap();
    let projected = checker.store.intern(Node::Proj(owner, 1, forged));
    assert!(checker.infer(projected, DEPTH).is_err());
}
