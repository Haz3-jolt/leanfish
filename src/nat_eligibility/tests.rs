use super::*;
use fixture::*;

mod fixture;

#[test]
fn canonical_add_is_eligible() {
    let fixture = Fixture::new();
    let view = fixture.view();
    let witness = authenticate(&view, ADD).unwrap();
    assert_eq!(witness.op(), NatOp::Add);
    assert_eq!(witness.head(), ADD);
    assert_eq!(witness.nat(), NAT);
    assert_eq!(witness.result(), NatResultType::Nat(NAT));
}

#[test]
fn constant_zero_add_is_not_native() {
    let mut fixture = Fixture::new();
    assert_eq!(
        fixture.terms["Control.add"],
        fixture.terms["Control.forged"]
    );
    fixture.replace_body("Control.add", "Control.forged");
    fixture.denies(ADD);
}

#[test]
fn operation_schema_mutations() {
    for (head, key) in [
        (ADD, "Control.add"),
        (MUL, "Control.mul"),
        (BEQ, "Control.beq"),
    ] {
        for term in [key.to_owned(), format!("{key}.value")] {
            let mut fixture = Fixture::new();
            let original = fixture.terms[term.as_str()].clone();
            for (index, token) in original.iter().enumerate() {
                let replacement = match *token {
                    Const(NAT) => Const(BOOL),
                    Const(TRUE) => Const(FALSE),
                    Const(FALSE) => Const(TRUE),
                    RecOne(name) => RecU(name),
                    Var(index) => Var(index + 1),
                    _ => Type,
                };
                fixture.terms.get_mut(term.as_str()).unwrap()[index] = replacement;
                fixture.denies(head);
                fixture.terms.get_mut(term.as_str()).unwrap()[index] = *token;
            }
            fixture.terms.get_mut(term.as_str()).unwrap().push(Var(0));
            fixture.denies(head);
        }
    }
    let mut fixture = Fixture::new();
    fixture.replace_body("Control.add", "Control.mul");
    fixture.denies(ADD);
    for op in [
        NatOp::Sub,
        NatOp::Div,
        NatOp::Mod,
        NatOp::Gcd,
        NatOp::Pow,
        NatOp::Ble,
        NatOp::Land,
        NatOp::Lor,
        NatOp::Xor,
        NatOp::ShiftLeft,
        NatOp::ShiftRight,
    ] {
        let mut fixture = Fixture::new();
        fixture.add_op = op;
        fixture.denies(ADD);
    }
}

#[test]
fn changed_dependency_closes_gate() {
    let mut fixture = Fixture::new();
    assert_eq!(authenticate(&fixture.view(), MUL).unwrap().op(), NatOp::Mul);
    fixture.replace_body("Control.add", "Control.forged");
    fixture.denies(MUL);
    for key in [
        "Nat",
        "Nat.zero",
        "Nat.succ",
        "Nat.rec",
        "Nat.rec.zero",
        "Nat.rec.succ",
    ] {
        let mut fixture = Fixture::new();
        for index in 0..fixture.terms[key].len() {
            let saved = std::mem::replace(&mut fixture.terms.get_mut(key).unwrap()[index], Var(99));
            for head in [ADD, MUL, BEQ] {
                fixture.denies(head);
            }
            fixture.terms.get_mut(key).unwrap()[index] = saved;
        }
    }
    let mut view = fixture.view();
    view.recursor.as_mut().unwrap().rules.swap(0, 1);
    assert!(authenticate(&view, BEQ).is_err());
}

#[test]
fn unresolved_prerequisites_decline() {
    let mut fixture = Fixture::new();
    fixture.denies(NameId(987));
    fixture.unchecked = Some(ADD);
    fixture.denies(ADD);
    fixture.denies(MUL);
    fixture.unchecked = None;
    fixture.unsafe_decl = Some(ADD);
    fixture.denies(MUL);
    fixture.unsafe_decl = None;
    fixture.terms.remove("Control.add.value");
    fixture.denies(MUL);
    let mut fixture = Fixture::new();
    let body = fixture.terms.get_mut("Control.mul.value").unwrap();
    let helper = body.iter_mut().find(|token| **token == Const(ADD)).unwrap();
    *helper = Const(MUL);
    fixture.denies(MUL);
    let mut view = fixture.view();
    view.boolean = None;
    assert!(authenticate(&view, BEQ).is_err());
    assert!(authenticate(&view, ADD).is_ok());
    view.recursor = None;
    assert!(authenticate(&view, ADD).is_err());
    let mut view = fixture.view();
    view.nat = None;
    assert!(authenticate(&view, ADD).is_err());
}

#[test]
fn canonical_bool_result() {
    let fixture = Fixture::new();
    let view = fixture.view();
    let witness = authenticate(&view, BEQ).unwrap();
    assert_eq!(witness.op(), NatOp::Beq);
    assert_eq!(
        witness.result(),
        NatResultType::Bool {
            family: BOOL,
            false_ctor: FALSE,
            true_ctor: TRUE,
        }
    );
}

#[test]
fn swapped_bool_is_not_native() {
    let fixture = Fixture::new();
    for order in [[TRUE, FALSE], [FALSE, SUCC], [FALSE, FALSE]] {
        let mut view = fixture.view();
        view.boolean.as_mut().unwrap().ordered = order;
        assert!(authenticate(&view, BEQ).is_err());
    }
    let mut fixture = Fixture::new();
    fixture
        .terms
        .insert("Bool.true", vec![Pi, Const(BOOL), Const(BOOL)]);
    fixture.denies(BEQ);
}

#[test]
fn descriptor_is_scoped_to_checked_head() {
    let fixture = Fixture::new();
    let foreign = Fixture::new();
    let view = fixture.view();
    let witness = authenticate(&view, ADD).unwrap();
    assert!(witness.matches(&view, ADD));
    assert!(!witness.matches(&view, MUL));
    assert!(!witness.matches(&foreign.view(), ADD));
    let mut wrong = fixture.view();
    wrong.nat.as_mut().unwrap().name = BOOL;
    assert!(!witness.matches(&wrong, ADD));
    assert!(authenticate(&wrong, ADD).is_err());
}

#[test]
fn forged_mul_is_not_native() {
    let mut fixture = Fixture::new();
    fixture.replace_body("Control.mul", "Control.forged");
    fixture.denies(MUL);
}

#[test]
fn sampled_lor_is_not_native() {
    let fixture = Fixture::new();
    fixture.denies(LOR);
}

#[test]
fn production_gate_requires_checked_evidence() {
    let metadata = include_str!("../../tests/fixtures/identity.ndjson")
        .lines()
        .next()
        .unwrap();
    let export = [
        metadata,
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"add"}}"#,
        r#"{"const":{"name":2,"us":[]},"ie":0}"#,
        r#"{"in":3,"str":{"pre":0,"str":"probe"}}"#,
        r#"{"ie":1,"sort":0}"#,
        r#"{"def":{"all":[3],"levelParams":[],"name":3,"type":1,"value":0,"safety":"safe","hints":"opaque"}}"#,
    ]
    .join("\n");
    assert_eq!(
        crate::check_export(export.as_bytes()),
        Err(CheckError::Invalid("unknown constant"))
    );
}
