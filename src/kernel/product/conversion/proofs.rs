use super::*;

#[kani::proof]
fn whnf_budget() {
    use super::super::{charge_visit, enter_frame};
    let visits: usize = kani::any();
    let depth: usize = kani::any();
    let mut remaining = visits;
    let entry = enter_frame(&mut remaining, depth);
    assert_eq!(entry.is_ok(), visits > 0 && depth > 0);
    if let Ok(child) = entry {
        assert_eq!(child, depth - 1);
        assert_eq!(remaining, visits - 1);
        let tail = charge_visit(&mut remaining);
        assert_eq!(tail.is_ok(), visits > 1);
        if tail.is_ok() {
            assert_eq!(remaining, visits - 2);
            let nested = enter_frame(&mut remaining, child);
            assert_eq!(nested.is_ok(), visits > 2 && depth > 1);
            kani::cover!(depth == 1 && visits > 2 && nested.is_err());
            kani::cover!(nested == Ok(0));
        }
        kani::cover!(tail.is_err());
    }
}

#[kani::proof]
fn beta_zeta() {
    let node: Node = kani::any();
    let args: [Id; 3] = kani::any();
    let count: usize = kani::any();
    kani::assume(count <= args.len());
    let result = binding_redex(node, &args[..count]);
    match node {
        Node::Lam(_, body) if count != 0 => {
            assert_eq!(result, Some((body, args[0], 1)));
            kani::cover!(count == 3);
        }
        Node::Let(_, value, body) => {
            assert_eq!(result, Some((body, value, 0)));
            kani::cover!(count == 1 && value != args[0]);
        }
        _ => {
            assert!(result.is_none());
            kani::cover!(matches!(node, Node::Lam(..)));
        }
    }
}

#[kani::proof]
fn projection_and_iota() {
    let args: [Id; 6] = kani::any();
    let size: usize = kani::any();
    let params: usize = kani::any();
    let count: usize = kani::any();
    let index: usize = kani::any();
    kani::assume(size <= args.len());
    let actual = fields(&args[..size], params, count);
    if params as u128 + count as u128 == size as u128 {
        let values = actual.unwrap();
        assert_eq!(values.len(), count);
        if index < count {
            assert_eq!(values[index], args[params + index]);
            kani::cover!(params == 2 && index == 1);
        }
    } else {
        assert!(actual.is_none());
        kani::cover!(count == usize::MAX);
    }
    let motives: usize = kani::any();
    let minors: usize = kani::any();
    let indices: usize = kani::any();
    let expected = params as u128 + motives as u128 + minors as u128 + indices as u128;
    assert_eq!(
        major_position(params, motives, minors, indices),
        usize::try_from(expected).ok()
    );
    kani::cover!(expected > usize::MAX as u128);
}

#[kani::proof]
fn structure_eta_guard() {
    let count: usize = kani::any();
    let indices: usize = kani::any();
    let eta: bool = kani::any();
    let projections: bool = kani::any();
    kani::assume(count <= 2);
    let constructors = [2, 3].map(|name| ConstructorInfo {
        name: NameId(name),
        num_fields: kani::any(),
        rhs: None,
    });
    let allowed = eta_candidate(eta, projections, indices, &constructors[..count]);
    let enabled = eta && projections;
    assert_eq!(allowed.is_some(), enabled && count == 1 && indices == 0);
    kani::cover!(allowed.is_some_and(|ctor| ctor.num_fields == 2));
    kani::cover!(enabled && count == 2 && allowed.is_none());
    kani::cover!(!eta && projections && count == 1 && indices == 0 && allowed.is_none());
}

#[kani::proof]
fn proof_irrelevance() {
    let left: bool = kani::any();
    let right: bool = kani::any();
    let equal: bool = kani::any();
    let missing: bool = kani::any();
    let result = classify(left, right, || {
        if missing {
            Err(Unsupported("no evidence"))
        } else {
            Ok(equal)
        }
    });
    assert_eq!(
        result == Ok(CommonType::Proof),
        !missing && equal && left && right
    );
    assert_eq!(
        result == Ok(CommonType::Data),
        !missing && equal && !left && !right
    );
    kani::cover!(left && right && result.is_err());
    kani::cover!(left && right && result == Ok(CommonType::Proof));
    kani::cover!(left != right && equal);
}

#[kani::proof]
fn natural_successor() {
    let n: u32 = kani::any();
    let target: u32 = kani::any();
    let result = peel_successor(Magnitude::Small(n), |_| unreachable!()).unwrap();
    assert_eq!(
        result == Some(Magnitude::Small(target)),
        u64::from(n) == u64::from(target) + 1
    );
    assert_eq!(result.is_none(), n == 0);
    let checked: crate::export::CheckedNat = kani::any();
    let [family, zero, succ] = checked.constants();
    let witness = kani::any::<bool>().then_some(&checked);
    let owner: NameId = kani::any();
    let literal = Natural {
        family: kani::any(),
        value: Magnitude::Small(n),
    };
    let authenticated = witness.is_some() && owner == family && literal.family == family;
    let view = successor_view(witness, owner, literal, |_| unreachable!());
    assert_eq!(view.is_ok(), authenticated && n > 0);
    if let Ok((head, field)) = view {
        assert_eq!(head, succ);
        if n == 1 {
            assert_eq!(field, Node::Const(zero, 0));
        } else {
            assert_eq!(
                field,
                Node::Nat(Natural {
                    family,
                    value: Magnitude::Small(n - 1)
                })
            );
        }
        kani::cover!(n == 1);
        kani::cover!(n > 1);
    }
    let large = Natural {
        value: Magnitude::Interned(n),
        ..literal
    };
    let denied = successor_view(witness, owner, large, |id| {
        assert!(authenticated && id == n);
        Err(CONVERSION)
    });
    assert!(denied.is_err());
    kani::cover!(witness.is_some() && owner != family && literal.family == family);
    kani::cover!(n == 0);
    kani::cover!(n == u32::MAX && target == n - 1);
}
