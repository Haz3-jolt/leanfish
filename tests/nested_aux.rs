#[path = "../examples/nested_aux/specialize.rs"]
mod specialize;

use leanfish::CheckError::Unsupported;
use specialize::Head::Original;
use specialize::Term::{Lam, Pi, Sort, Var};
use specialize::*;

fn call(head: Head, levels: &[u32], args: Vec<Term>) -> Term {
    Term::Call(Call {
        head,
        levels: levels.to_vec(),
        args,
    })
}

fn app(name: u32, args: Vec<Term>) -> Term {
    call(Original(name), &[], args)
}

fn pi(domain: Term, body: Term) -> Term {
    Pi(Box::new(domain), Box::new(body))
}

fn rose() -> Origin {
    Origin {
        member: 10,
        parameters: vec![Sort(1)],
        levels: vec![],
    }
}

fn parcel() -> Block {
    Block {
        parameters: 1,
        levels: vec![],
        declarations: vec![
            Decl {
                name: 1,
                owner: None,
                body: Sort(1),
            },
            Decl {
                name: 3,
                owner: Some(1),
                body: pi(Var(0), app(1, vec![Var(1)])),
            },
        ],
    }
}

fn assumed<'a>(origin: &'a Origin, block: &'a Block, uniform: &'a [Term]) -> OccurrenceView<'a> {
    OccurrenceView {
        origin,
        block: Some(block),
        member: block.declarations[0].name,
        uniform,
        site: call(
            Original(block.declarations[0].name),
            &block.levels,
            uniform.to_vec(),
        ),
        locals: 0,
    }
}

#[test]
fn specializes_checked_container() {
    let origin = rose();
    let block = parcel();
    let uniform = [app(10, vec![Var(0)])];
    let result = specialize(&[assumed(&origin, &block, &uniform)]).unwrap();
    let [family, pack] = result.declarations.as_slice() else {
        panic!()
    };
    assert_eq!(family.ty, pi(Sort(1), Sort(1)));
    assert_eq!(pack.owner.as_ref(), Some(&family.name));
    assert_eq!(
        pack.ty,
        pi(
            Sort(1),
            pi(
                app(10, vec![Var(0)]),
                call(family.name.clone(), &[], vec![Var(1)])
            )
        )
    );
}

#[test]
fn ordinary_field_sharing_a_reserved_head_declines() {
    let origin = rose();
    let parcel = parcel();
    let parcel_unit = app(1, vec![app(7, vec![])]);
    let envelope = Block {
        parameters: 1,
        levels: vec![],
        declarations: vec![
            Decl {
                name: 5,
                owner: None,
                body: Sort(1),
            },
            Decl {
                name: 6,
                owner: Some(5),
                body: pi(parcel_unit.clone(), pi(Var(1), app(5, vec![Var(2)]))),
            },
        ],
    };
    let uniform = [app(10, vec![Var(0)])];
    let view = || assumed(&origin, &envelope, &uniform);
    let alone = specialize(&[view()]).unwrap();
    assert_eq!(
        alone.declarations[1].ty,
        pi(
            Sort(1),
            pi(
                parcel_unit,
                pi(
                    app(10, vec![Var(1)]),
                    call(alone.declarations[0].name.clone(), &[], vec![Var(2)])
                )
            )
        )
    );
    assert!(matches!(
        specialize(&[assumed(&origin, &parcel, &uniform), view()]),
        Err(Unsupported("unmatched auxiliary occurrence"))
    ));
}

#[test]
fn nested_name_capture_is_not_an_alias() {
    let origin = rose();
    let block = parcel();
    let uniform = [app(10, vec![Var(0)])];
    let result = specialize(&[assumed(&origin, &block, &uniform)]).unwrap();
    let family = &result.declarations[0].name;
    let pack = &result.declarations[1].name;
    assert_ne!(family, pack);
    for (name, spelling) in [
        (84, "_nested.Parcel_1"),
        (85, "_nested.Parcel_1.pack"),
        (86, "_nested.Parcel_1.rec"),
    ] {
        let forged = app(name, vec![Var(0)]);
        assert_ne!(*family, Original(name), "{spelling}");
        assert_ne!(*pack, Original(name), "{spelling}");
        assert_eq!(result.forward(&forged, 0).unwrap(), forged);
        assert_eq!(result.restore(&forged, 0).unwrap(), forged);
    }
}

#[test]
fn nested_binder_index_preserves_scope() {
    let origin = Origin {
        member: 33,
        ..rose()
    };
    let block = Block {
        parameters: 2,
        levels: vec![],
        declarations: vec![
            Decl {
                name: 22,
                owner: None,
                body: Sort(0),
            },
            Decl {
                name: 29,
                owner: Some(22),
                body: pi(Var(1), app(22, vec![Var(2), Var(1)])),
            },
        ],
    };
    let predicate = |domain, outer| {
        Lam(
            Box::new(Var(domain)),
            Box::new(app(33, vec![Var(outer), Var(0)])),
        )
    };
    let uniform = [Var(0), predicate(0, 1)];
    let site = app(22, vec![Var(1), predicate(1, 2)]);
    let view = OccurrenceView {
        locals: 1,
        site: site.clone(),
        ..assumed(&origin, &block, &uniform)
    };
    let result = specialize(&[view]).unwrap();
    let input = pi(Var(0), site);
    let mapped = result.forward(&input, 0).unwrap();
    assert_eq!(
        mapped,
        pi(
            Var(0),
            call(result.declarations[0].name.clone(), &[], vec![Var(1)])
        )
    );
    assert_eq!(result.restore(&mapped, 0).unwrap(), input);
    assert_eq!(result.declarations[1].ty, pi(Sort(1), mapped));
    for wrong in [predicate(0, 2), predicate(1, 1), predicate(1, 0)] {
        assert!(result.forward(&app(22, vec![Var(1), wrong]), 1).is_err());
    }
}

#[test]
fn uniform_spine_is_not_the_index_spine() {
    let origin = Origin {
        member: 10,
        parameters: vec![Sort(1), Sort(1)],
        levels: vec![4],
    };
    let block = Block {
        parameters: 2,
        levels: vec![7, 5],
        declarations: vec![Decl {
            name: 1,
            owner: None,
            body: pi(Var(1), Sort(1)),
        }],
    };
    let nested = call(Original(10), &[4], vec![Var(1), Var(0)]);
    let uniform = [Var(1), nested.clone()];
    let apply = |args| call(Original(1), &[7, 5], args);
    let mut view = assumed(&origin, &block, &uniform);
    view.site = apply(vec![Var(1), nested.clone(), app(20, vec![])]);
    let result = specialize(&[view]).unwrap();
    let family = &result.declarations[0];
    assert_eq!(family.ty, pi(Sort(1), pi(Sort(1), pi(Var(1), Sort(1)))));
    for index in [20, 21] {
        let input = apply(vec![Var(1), nested.clone(), app(index, vec![])]);
        let expected = call(
            family.name.clone(),
            &[4],
            vec![Var(1), Var(0), app(index, vec![])],
        );
        assert_eq!(result.forward(&input, 0).unwrap(), expected);
        assert_eq!(result.restore(&expected, 0).unwrap(), input);
    }
    for args in [
        vec![Var(1)],
        vec![nested.clone(), Var(1)],
        vec![nested.clone(), nested.clone()],
        vec![Var(0), nested.clone()],
    ] {
        let mut changed = args;
        changed.push(app(20, vec![]));
        assert!(result.forward(&apply(changed), 0).is_err());
    }
    let wrong_levels = call(Original(1), &[5, 7], vec![Var(1), nested, app(20, vec![])]);
    assert!(result.forward(&wrong_levels, 0).is_err());
}

#[test]
fn inverse_specialization_round_trip() {
    let origin = rose();
    let block = parcel();
    let uniform = [app(10, vec![Var(0)])];
    let result = specialize(&[assumed(&origin, &block, &uniform)]).unwrap();
    let foreign = specialize(&[assumed(&origin, &block, &uniform)]).unwrap();
    let input = app(3, vec![app(10, vec![Var(1)]), Var(0)]);
    let pack = result.declarations[1].name.clone();
    let mapped = result.forward(&input, 1).unwrap();
    assert_eq!(mapped, call(pack.clone(), &[], vec![Var(1), Var(0)]));
    assert_eq!(result.restore(&mapped, 1).unwrap(), input);
    assert!(foreign.restore(&mapped, 1).is_err());
    for forged in [
        call(pack.clone(), &[], vec![Var(0), Var(0)]),
        call(pack.clone(), &[1], vec![Var(1), Var(0)]),
        call(pack, &[], vec![Var(1)]),
    ] {
        assert!(result.restore(&forged, 1).is_err());
    }
}

#[test]
fn nested_pi_argument_round_trip() {
    let origin = rose();
    let block = parcel();
    let inner = [app(10, vec![Var(0)])];
    let outer = [pi(Var(0), app(1, vec![app(10, vec![Var(1)])]))];
    let result = specialize(&[
        assumed(&origin, &block, &inner),
        assumed(&origin, &block, &outer),
    ])
    .unwrap();
    let inner_id = result.declarations[0].name.clone();
    let outer_id = result.declarations[2].name.clone();
    assert_ne!(inner_id, outer_id);
    let field = pi(Var(0), call(inner_id, &[], vec![Var(1)]));
    assert_eq!(
        result.declarations[3].ty,
        pi(
            Sort(1),
            pi(field, call(outer_id.clone(), &[], vec![Var(1)]))
        )
    );
    let input = app(1, outer.to_vec());
    let mapped = result.forward(&input, 0).unwrap();
    assert_eq!(mapped, call(outer_id, &[], vec![Var(0)]));
    assert_eq!(result.restore(&mapped, 0).unwrap(), input);
}

#[test]
fn second_mutual_member_keeps_owner() {
    let origin = rose();
    let mut block = parcel();
    block.declarations.extend([
        Decl {
            name: 5,
            owner: None,
            body: Sort(1),
        },
        Decl {
            name: 6,
            owner: Some(5),
            body: pi(app(1, vec![Var(0)]), app(5, vec![Var(1)])),
        },
    ]);
    block.declarations[1].body = pi(app(5, vec![Var(0)]), app(1, vec![Var(1)]));
    let uniform = [app(10, vec![Var(0)])];
    let mut view = assumed(&origin, &block, &uniform);
    view.member = 5;
    view.site = app(5, uniform.to_vec());
    let result = specialize(&[view]).unwrap();
    let [first, _, second, ctor] = result.declarations.as_slice() else {
        panic!()
    };
    assert_eq!(ctor.owner.as_ref(), Some(&second.name));
    assert_eq!(
        ctor.ty,
        pi(
            Sort(1),
            pi(
                call(first.name.clone(), &[], vec![Var(0)]),
                call(second.name.clone(), &[], vec![Var(1)])
            )
        )
    );
    let input = app(6, vec![app(10, vec![Var(1)]), Var(0)]);
    assert_eq!(
        result
            .restore(&result.forward(&input, 1).unwrap(), 1)
            .unwrap(),
        input
    );
}

#[test]
fn unresolved_nested_prerequisites_decline() {
    assert!(matches!(specialize(&[]), Err(Unsupported(_))));
    let origin = rose();
    let block = parcel();
    let uniform = [app(10, vec![Var(0)])];
    let view = || assumed(&origin, &block, &uniform);
    assert!(matches!(
        specialize(&[OccurrenceView {
            block: None,
            ..view()
        }]),
        Err(Unsupported(_))
    ));
    assert!(
        specialize(&[OccurrenceView {
            member: 3,
            ..view()
        }])
        .is_err()
    );
    assert!(
        specialize(&[OccurrenceView {
            locals: usize::MAX,
            ..view()
        }])
        .is_err()
    );
    let result = specialize(&[view()]).unwrap();
    let deep = (0..100).fold(Var(0), |body, _| pi(Sort(1), body));
    assert!(matches!(result.forward(&deep, 0), Err(Unsupported(_))));
    assert!(result.forward(&Var(1), 0).is_err());
    let escaped = [app(10, vec![Var(1)])];
    assert!(specialize(&[assumed(&origin, &block, &escaped)]).is_err());
    let mut broken = parcel();
    broken.declarations[1].owner = Some(3);
    assert!(specialize(&[assumed(&origin, &broken, &uniform)]).is_err());
    let different = rose();
    assert!(specialize(&[view(), assumed(&different, &block, &uniform)]).is_err());
    let reused = specialize(&[view(), view()]).unwrap();
    assert_eq!(reused.declarations.len(), 2);
}

#[test]
fn renaming_preserves_specialization() {
    let mut origin = rose();
    origin.member = 87;
    let mut block = parcel();
    block.declarations[0].name = 11;
    block.declarations[1] = Decl {
        name: 34,
        owner: Some(11),
        body: pi(Var(0), app(11, vec![Var(1)])),
    };
    let uniform = [app(87, vec![Var(0)])];
    let result = specialize(&[assumed(&origin, &block, &uniform)]).unwrap();
    let input = app(11, uniform.to_vec());
    let mapped = call(result.declarations[0].name.clone(), &[], vec![Var(0)]);
    assert_eq!(result.forward(&input, 0).unwrap(), mapped);
    assert_eq!(result.restore(&mapped, 0).unwrap(), input);
}
