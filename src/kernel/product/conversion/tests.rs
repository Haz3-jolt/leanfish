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
        let constant = checker.lower(reference, DEPTH).unwrap();
        let sort = checker.lower(prop, DEPTH).unwrap();
        if body == Some(reference) {
            assert!(matches!(
                checker.defeq(constant, sort, 8),
                Err(Unsupported(_))
            ));
        } else {
            assert_eq!(checker.defeq(constant, sort, 8), Ok(body.is_some()));
        }
        assert!(matches!(checker.defeq(sort, sort, 0), Err(Unsupported(_))));
        checker.remaining = 0;
        assert!(matches!(checker.whnf(sort, DEPTH), Err(Unsupported(_))));
    }
}

#[test]
fn beta_under_lambdas_never_captures() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    for depth in 1..=12 {
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let prop = checker.intern(Node::Sort(0));
        checker.context.push(prop);
        let outer = checker.intern(Node::Var(0));
        let mut body = checker.intern(Node::Var(depth));
        let mut captured = outer;
        for _ in 0..depth {
            body = checker.intern(Node::Lam(prop, body));
            captured = checker.intern(Node::Lam(prop, captured));
        }
        let function = checker.intern(Node::Lam(prop, body));
        let call = checker.intern(Node::App(function, outer));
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
    let prop = checker.intern(Node::Sort(0));
    let data = checker.infer(prop, DEPTH).unwrap();
    let recent = checker.intern(Node::Var(0));
    let earlier = checker.intern(Node::Var(1));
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
        let singleton = checker.lower(ty, DEPTH).unwrap();
        let prop = checker.intern(Node::Sort(0));
        let function = checker.intern(Node::Pi(prop, singleton));
        let first = checker.intern(Node::Var(1));
        let second = checker.intern(Node::Var(0));
        for domain in [singleton, function] {
            checker.context = vec![domain, domain];
            assert_eq!(checker.defeq(first, second, DEPTH), Ok(expected));
            assert_eq!(checker.context, [domain, domain]);
        }
    }
}

#[test]
fn two_field_projection_uses_the_checked_parameter_offset() {
    let prefix = include_str!("../../../../tests/fixtures/prod-snd.ndjson")
        .split_once(r#"{"inductive""#)
        .unwrap()
        .0;
    let mut arena = Arena::default();
    let mut decoder = crate::export::Decoder::new(prefix.as_bytes());
    while decoder.next_record(&mut arena).unwrap().is_some() {}
    let owner = NameId(1);
    let constructor = NameId(6);
    let mut family = signature(owner, arena.resolve(4).unwrap());
    let mut ctor = signature(constructor, arena.resolve(14).unwrap());
    family.params = vec![NameId(2), NameId(3)];
    ctor.params = family.params.clone();
    family.inductive = Some(Box::new(InductiveInfo {
        family: owner,
        num_params: 2,
        num_indices: 0,
        num_minors: 1,
        num_motives: 1,
        has_projections: true,
        has_eta: true,
        k: false,
        constructors: vec![ConstructorInfo {
            name: constructor,
            num_fields: 2,
            rhs: None,
        }],
    }));
    let declarations = Declarations::from([(owner, family), (constructor, ctor)]);
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    checker.levels.push(vec![0, 0]);
    let head = checker.intern(Node::Const(constructor, 0));
    let prop = checker.intern(Node::Sort(0));
    let universe = checker.infer(prop, DEPTH).unwrap();
    let recent = checker.intern(Node::Var(0));
    checker.context = vec![universe, recent, prop];
    let other_type = checker.intern(Node::Var(2));
    let other = checker.intern(Node::Var(1));
    let pair = checker
        .apply_all(head, &[prop, other_type, recent, other])
        .unwrap();
    let pair_type = checker.infer(pair, DEPTH).unwrap();
    let wrapped = checker.intern(Node::Let(pair_type, pair, recent));
    for (index, value, ty) in [(0, recent, prop), (1, other, other_type)] {
        let projection = checker.intern(Node::Proj(owner, index, wrapped));
        assert_eq!(checker.infer(projection, DEPTH), Ok(ty));
        assert_eq!(checker.defeq(projection, value, DEPTH), Ok(true));
        let wrong = if index == 0 { other_type } else { prop };
        assert_eq!(checker.defeq(ty, wrong, DEPTH), Ok(false));
    }
    let forged = checker
        .apply_all(head, &[prop, other_type, other, other])
        .unwrap();
    let projected = checker.intern(Node::Proj(owner, 1, forged));
    assert!(checker.infer(projected, DEPTH).is_err());
}
