use super::*;
use crate::term::NameId;

fn builder(nodes: &mut [Term]) -> impl FnMut(Term) -> u32 + '_ {
    let mut next = 0;
    move |term| {
        nodes[next] = term;
        next += 1;
        (next - 1) as u32
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn indexed_constructor() {
    let flags: Flags = kani::any();
    let hidden: bool = kani::any();
    let fields: u32 = kani::any();
    let ctor_index: u32 = kani::any();
    let ctor_level: u32 = kani::any();
    let mut nodes = [Sort(0); 16];
    let mut put = builder(&mut nodes);
    let prop = put(Sort(0));
    let source = put(Sort(1));
    let zero = put(Var(0));
    let one = put(Var(1));
    let two = put(Var(2));
    let index = put(Pi(one, prop));
    let point = put(Pi(zero, index));
    let family = put(Pi(source, point));
    let head = put(Const(10, ctor_level));
    let at_type = put(App(head, if hidden { two } else { one }));
    let at_point = put(App(at_type, if hidden { one } else { zero }));
    let at_index = put(Var(ctor_index));
    let result = put(App(at_point, at_index));
    let data = put(Pi(one, result));
    let point = put(Pi(zero, if hidden { data } else { result }));
    let ctor = put(Pi(source, point));
    drop(put);
    let candidate = Candidate {
        family: Signature {
            name: 10,
            params: vec![1],
            ty: family,
        },
        ctor: Signature {
            name: 11,
            params: vec![1],
            ty: ctor,
        },
        rec: Signature {
            name: 12,
            params: if hidden { vec![1] } else { vec![2, 1] },
            ty: 0,
        },
        target: Some(2),
        rhs: None,
        params: 2,
        indices: 1,
        fields,
        flags,
    };
    let checked = candidate.derive(Terms(&|id| Ok(nodes[id as usize])));
    let expected = !hidden
        && fields == 0
        && ctor_index == 0
        && ctor_level == 1
        && flags.large
        && flags.is_k
        && flags.rec_k
        && !flags.impredicative
        && !flags.eta
        && !flags.projections
        && !flags.recursive
        && !flags.unsafe_decl;
    assert_eq!(checked.is_ok(), expected);
    if hidden && (flags.large || flags.is_k || flags.rec_k) {
        assert!(matches!(checked, Err(Error::Invalid)));
    }
    kani::cover!(
        hidden && ctor_index == 1 && flags.large && matches!(checked, Err(Error::Invalid))
    );
    kani::cover!(hidden && ctor_index == 1 && matches!(checked, Err(Error::Unsupported)));
    kani::cover!(checked.is_ok());
}

fn premises(put: &mut impl FnMut(Term) -> u32) -> [u32; 4] {
    let source = put(Sort(1));
    let target = put(Sort(2));
    let zero = put(Var(0));
    let one = put(Var(1));
    let two = put(Var(2));
    let head = put(Const(10, 1));
    let at_type = put(App(head, two));
    let at_point = put(App(at_type, one));
    let proof = put(App(at_point, zero));
    let dependent = put(Pi(proof, target));
    let motive = put(Pi(one, dependent));
    let refl = put(Const(11, 1));
    let at_type = put(App(refl, two));
    let witness = put(App(at_type, one));
    let at_point = put(App(zero, one));
    let minor = put(App(at_point, witness));
    [minor, motive, zero, source]
}

#[kani::proof]
#[kani::unwind(8)]
fn indexed_elimination() {
    let result_index: u32 = kani::any();
    let major_index: u32 = kani::any();
    let rule_var: u32 = kani::any();
    let mut nodes = [Sort(0); 40];
    let mut put = builder(&mut nodes);
    let domains = premises(&mut put);
    let zero = put(Var(0));
    let three = put(Var(3));
    let four = put(Var(4));
    let head = put(Const(10, 1));
    let at_type = put(App(head, four));
    let at_point = put(App(at_type, three));
    let major_arg = put(Var(major_index));
    let major = put(App(at_point, major_arg));
    let result_arg = put(Var(result_index));
    let at_index = put(App(three, result_arg));
    let conclusion = put(App(at_index, zero));
    let proof = put(Pi(major, conclusion));
    let mut rec = put(Pi(three, proof));
    let mut rhs = put(Var(rule_var));
    for domain in domains {
        rec = put(Pi(domain, rec));
        rhs = put(Lam(domain, rhs));
    }
    drop(put);
    let schema = Schema {
        level: 1,
        family: Const(10, 1),
        ctor: Const(11, 1),
    };
    let signature = Signature {
        name: 12,
        params: vec![2, 1],
        ty: rec,
    };
    let base: Option<u32> = kani::any();
    let suffixed: Option<u32> = kani::any();
    let target =
        crate::export::motive_target(&[NameId(1)], &[NameId(2), NameId(1)], true, |index| {
            [base, suffixed][index].map(NameId)
        });
    let checked = schema.check_rec(
        Terms(&|id| Ok(nodes[id as usize])),
        &signature,
        Some(rhs),
        target.ok().flatten().map(|id| id.0),
    );
    let generated = base == Some(2) || (base == Some(1) && suffixed == Some(2));
    assert_eq!(
        checked.is_ok(),
        generated && major_index == 0 && result_index == 1 && rule_var == 0
    );
    kani::cover!(checked.is_ok() && base == Some(1));
    kani::cover!(checked.is_ok() && base == Some(2));
    kani::cover!(checked.is_err());
}

#[kani::proof]
#[kani::unwind(8)]
fn indexed_computation() {
    let call_index: u32 = kani::any();
    let ctor_point: u32 = kani::any();
    let mut nodes = [Sort(0); 44];
    let mut put = builder(&mut nodes);
    let domains = premises(&mut put);
    let zero = put(Var(0));
    let one = put(Var(1));
    let two = put(Var(2));
    let three = put(Var(3));
    let refl = put(Const(11, 1));
    let at_point = put(App(one, two));
    let at_type = put(App(refl, three));
    let witness = put(App(at_type, two));
    let mut probe = put(App(at_point, witness));
    let mut call = put(Rec(12, 2, 1));
    let argument = put(Var(call_index));
    let point = put(Var(ctor_point));
    let major = put(App(at_type, point));
    for arg in [three, two, one, zero, argument, major] {
        call = put(App(call, arg));
    }
    for domain in domains {
        probe = put(Pi(domain, probe));
        call = put(Lam(domain, call));
    }
    drop(put);
    let elim = Eliminator {
        family: 10,
        ctor: 11,
        rec: 12,
    };
    let signature = Signature {
        name: 13,
        params: vec![1, 2],
        ty: probe,
    };
    let terms = Terms(&|id| Ok(nodes[id as usize]));
    assert_eq!(terms.recursor(call), Some(12));
    let value = elim.compute(terms, &signature, call);
    kani::cover!(value.is_ok());
    kani::cover!(value.is_err());
    assert_eq!(
        value.ok(),
        (call_index == 2 && ctor_point == 2).then_some(zero)
    );
}
