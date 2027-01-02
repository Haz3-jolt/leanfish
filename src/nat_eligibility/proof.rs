use super::*;

const NAT: NameId = NameId(1);
const ZERO: NameId = NameId(2);
const SUCC: NameId = NameId(3);
const REC: NameId = NameId(4);
const BOOL: NameId = NameId(5);
const FALSE: NameId = NameId(6);
const TRUE: NameId = NameId(7);
const ADD: NameId = NameId(8);
const MUL: NameId = NameId(9);
const BEQ: NameId = NameId(10);
const NAT_TY: Token = Const(NAT);
const BOOL_TY: Token = Const(BOOL);

#[rustfmt::skip]
const ADD_BODY: [Token; 21] = [
    Lam, NAT_TY, Lam, NAT_TY, App, App, App, App, RecOne(REC), Lam, NAT_TY, NAT_TY, Var(1),
    Lam, NAT_TY, Lam, NAT_TY, App, Const(SUCC), Var(0), Var(0),
];

#[rustfmt::skip]
const MUL_BODY: [Token; 23] = [
    Lam, NAT_TY, Lam, NAT_TY, App, App, App, App, RecOne(REC), Lam, NAT_TY, NAT_TY, Const(ZERO),
    Lam, NAT_TY, Lam, NAT_TY, App, App, Const(ADD), Var(0), Var(3), Var(0),
];

#[rustfmt::skip]
const BEQ_BODY: [Token; 59] = [
    Lam, NAT_TY, Lam, NAT_TY, App, App, App, App, App, RecOne(REC), Lam, NAT_TY, Pi, NAT_TY, BOOL_TY,
    Lam, NAT_TY, App, App, App, App, RecOne(REC), Lam, NAT_TY, BOOL_TY, Const(TRUE),
    Lam, NAT_TY, Lam, BOOL_TY, Const(FALSE), Var(0),
    Lam, NAT_TY, Lam, Pi, NAT_TY, BOOL_TY, Lam, NAT_TY,
    App, App, App, App, RecOne(REC), Lam, NAT_TY, BOOL_TY, Const(FALSE),
    Lam, NAT_TY, Lam, BOOL_TY, App, Var(3), Var(1), Var(0), Var(1), Var(0),
];

struct Controls<'a> {
    add: Option<Term<'a>>,
    mul: Term<'a>,
    beq: Term<'a>,
}

impl CheckedDefinitions for Controls<'_> {
    fn definition(&self, head: NameId) -> Option<Definition<'_>> {
        let nat = &[Pi, NAT_TY, Pi, NAT_TY, NAT_TY];
        let boolean = &[Pi, NAT_TY, Pi, NAT_TY, BOOL_TY];
        let (op, ty, value) = match head {
            ADD => (NatOp::Add, nat, self.add?),
            MUL => (NatOp::Mul, nat, self.mul),
            BEQ => (NatOp::Beq, boolean, self.beq),
            _ => return None,
        };
        Some(Definition { op, ty, value })
    }
}

#[rustfmt::skip]
fn view<'a>(controls: &'a Controls<'_>) -> CheckedDeclView<'a> {
    CheckedDeclView {
        nat: Some(Family {
            name: NAT, ty: &[Type], ordered: [ZERO, SUCC],
            first: (ZERO, &[NAT_TY]), second: (SUCC, &[Pi, NAT_TY, NAT_TY]),
        }),
        boolean: Some(Family {
            name: BOOL, ty: &[Type], ordered: [FALSE, TRUE],
            first: (FALSE, &[BOOL_TY]), second: (TRUE, &[BOOL_TY]),
        }),
        recursor: Some(Recursor {
            name: REC, owner: NAT,
            ty: &[
                Pi, Pi, NAT_TY, SortU, Pi, App, Var(0), Const(ZERO),
                Pi, Pi, NAT_TY, Pi, App, Var(2), Var(0), App, Var(3), App, Const(SUCC), Var(1),
                Pi, NAT_TY, App, Var(3), Var(0),
            ],
            rules: [
                (ZERO, &[
                    Lam, Pi, NAT_TY, SortU, Lam, App, Var(0), Const(ZERO),
                    Lam, Pi, NAT_TY, Pi, App, Var(2), Var(0), App, Var(3), App, Const(SUCC), Var(1),
                    Var(1),
                ]),
                (SUCC, &[
                    Lam, Pi, NAT_TY, SortU, Lam, App, Var(0), Const(ZERO),
                    Lam, Pi, NAT_TY, Pi, App, Var(2), Var(0), App, Var(3), App, Const(SUCC), Var(1),
                    Lam, NAT_TY, App, App, Var(1), Var(0),
                    App, App, App, App, RecU(REC), Var(3), Var(2), Var(1), Var(0),
                ]),
            ],
        }),
        definitions: controls,
    }
}

#[kani::proof]
#[kani::unwind(37)]
fn addition_and_scope() {
    let mut body = ADD_BODY;
    let branch = NameId(kani::any());
    body[18] = Const(branch);
    let controls = Controls {
        add: Some(&body),
        mul: &MUL_BODY,
        beq: &BEQ_BODY,
    };
    let mut local = view(&controls);
    let foreign = view(&controls);
    let owner = NameId(kani::any());
    local.recursor.as_mut().unwrap().owner = owner;
    let actual = authenticate(&local, ADD);
    assert_eq!(actual.is_ok(), owner == NAT && branch == SUCC);
    kani::cover!(actual.is_ok());
    kani::cover!(actual.is_err() && branch == SUCC);
    if let Ok(op) = actual {
        let head = NameId(kani::any());
        assert_eq!(op.matches(&local, head), head == ADD);
        assert!(!op.matches(&foreign, ADD));
        assert_eq!(op.head(), ADD);
        assert_eq!(op.op(), NatOp::Add);
        assert_eq!(op.nat(), NAT);
        assert_eq!(op.result(), NatResultType::Nat(NAT));
    }
}

#[kani::proof]
#[kani::unwind(37)]
fn multiplication_dependency() {
    let mut body = MUL_BODY;
    let helper = NameId(kani::any());
    body[19] = Const(helper);
    let available: bool = kani::any();
    let forged: bool = kani::any();
    let zero = [Lam, NAT_TY, Lam, NAT_TY, Const(ZERO)];
    let add: Term<'_> = if forged { &zero } else { &ADD_BODY };
    let controls = Controls {
        add: available.then_some(add),
        mul: &body,
        beq: &BEQ_BODY,
    };
    let mut local = view(&controls);
    let swapped: bool = kani::any();
    if swapped {
        local.recursor.as_mut().unwrap().rules.swap(0, 1);
    }
    let actual = authenticate(&local, MUL);
    assert_eq!(
        actual.is_ok(),
        available && !forged && helper == ADD && !swapped
    );
    kani::cover!(actual.is_ok());
    kani::cover!(actual.is_err() && available && forged && helper == ADD && !swapped);
}

#[kani::proof]
#[kani::unwind(61)]
fn ordered_equality() {
    let mut body = BEQ_BODY;
    let base = NameId(kani::any());
    body[25] = Const(base);
    let controls = Controls {
        add: None,
        mul: &MUL_BODY,
        beq: &body,
    };
    let mut local = view(&controls);
    let first = NameId(kani::any());
    let second = NameId(kani::any());
    local.boolean.as_mut().unwrap().ordered = [first, second];
    let actual = authenticate(&local, BEQ);
    assert_eq!(
        actual.is_ok(),
        first == FALSE && second == TRUE && base == TRUE
    );
    kani::cover!(actual.is_ok());
    kani::cover!(actual.is_err() && first == TRUE && second == FALSE && base == TRUE);
    if let Ok(op) = actual {
        assert_eq!(op.op(), NatOp::Beq);
        assert_eq!(
            op.result(),
            NatResultType::Bool {
                family: BOOL,
                false_ctor: FALSE,
                true_ctor: TRUE
            }
        );
    }
}
