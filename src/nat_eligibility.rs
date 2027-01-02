use crate::CheckError;
use crate::term::NameId;
use Token::*;

#[cfg(kani)]
mod proof;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NatOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Gcd,
    Pow,
    Ble,
    Beq,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NatResultType {
    Nat(NameId),
    Bool {
        family: NameId,
        false_ctor: NameId,
        true_ctor: NameId,
    },
}

pub(crate) struct ValidatedNatOp<'a> {
    origin: &'a CheckedDeclView<'a>,
    head: NameId,
    op: NatOp,
    nat: NameId,
    result: NatResultType,
}

impl ValidatedNatOp<'_> {
    pub(crate) fn matches(&self, view: &CheckedDeclView<'_>, head: NameId) -> bool {
        std::ptr::eq(self.origin, view) && self.head == head
    }

    pub(crate) fn head(&self) -> NameId {
        self.head
    }

    pub(crate) fn op(&self) -> NatOp {
        self.op
    }

    pub(crate) fn nat(&self) -> NameId {
        self.nat
    }

    pub(crate) fn result(&self) -> NatResultType {
        self.result
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Token {
    Pi,
    Lam,
    App,
    Type,
    SortU,
    Var(u32),
    Const(NameId),
    RecU(NameId),
    RecOne(NameId),
}

type Term<'a> = &'a [Token];

#[derive(Clone, Copy)]
struct Family<'a> {
    name: NameId,
    ty: Term<'a>,
    ordered: [NameId; 2],
    first: (NameId, Term<'a>),
    second: (NameId, Term<'a>),
}

impl Family<'_> {
    fn ordered_pair(&self, second_type: Term<'_>) -> bool {
        self.ty == [Type]
            && self.ordered == [self.first.0, self.second.0]
            && self.first.0 != self.second.0
            && self.first.1 == [Const(self.name)]
            && self.second.1 == second_type
    }
}

#[derive(Clone, Copy)]
struct Recursor<'a> {
    name: NameId,
    owner: NameId,
    ty: Term<'a>,
    rules: [(NameId, Term<'a>); 2],
}

struct Definition<'a> {
    op: NatOp,
    ty: Term<'a>,
    value: Term<'a>,
}

trait CheckedDefinitions {
    fn definition(&self, head: NameId) -> Option<Definition<'_>>;
}

pub(crate) struct CheckedDeclView<'a> {
    nat: Option<Family<'a>>,
    recursor: Option<Recursor<'a>>,
    boolean: Option<Family<'a>>,
    definitions: &'a dyn CheckedDefinitions,
}

#[rustfmt::skip]
fn canonical_recursion(family: Family<'_>, rec: Recursor<'_>) -> bool {
    let nat = Const(family.name);
    let [zero, succ] = family.ordered.map(Const);
    let [(base, base_rhs), (step, step_rhs)] = rec.rules;
    let minors = [
        Lam, Pi, nat, SortU,
        Lam, App, Var(0), zero,
        Lam, Pi, nat, Pi, App, Var(2), Var(0), App, Var(3), App, succ, Var(1),
    ];
    family.ordered_pair(&[Pi, nat, nat])
        && rec.owner == family.name
        && [base, step] == family.ordered
        && rec.ty == [
            Pi, Pi, nat, SortU,
            Pi, App, Var(0), zero,
            Pi, Pi, nat, Pi, App, Var(2), Var(0), App, Var(3), App, succ, Var(1),
            Pi, nat, App, Var(3), Var(0),
        ]
        && base_rhs.strip_prefix(&minors) == Some(&[Var(1)][..])
        && step_rhs.strip_prefix(&minors) == Some(&[
            Lam, nat, App, App, Var(1), Var(0),
            App, App, App, App, RecU(rec.name), Var(3), Var(2), Var(1), Var(0),
        ][..])
}

#[rustfmt::skip]
fn addition(def: &Definition<'_>, nat: Token, rec: Token, succ: Token) -> bool {
    def.op == NatOp::Add
        && def.ty == [Pi, nat, Pi, nat, nat]
        && def.value == [
            Lam, nat, Lam, nat,
            App, App, App, App, rec, Lam, nat, nat, Var(1),
            Lam, nat, Lam, nat, App, succ, Var(0), Var(0),
        ]
}

#[rustfmt::skip]
fn equality(def: &Definition<'_>, nat: Token, rec: Token, family: Family<'_>) -> Option<NatResultType> {
    let boolean = Const(family.name);
    let [false_ctor, true_ctor] = family.ordered;
    (family.ordered_pair(&[boolean])
        && def.ty == [Pi, nat, Pi, nat, boolean]
        && def.value == [
            Lam, nat, Lam, nat,
            App, App, App, App, App, rec, Lam, nat, Pi, nat, boolean,
            Lam, nat, App, App, App, App, rec, Lam, nat, boolean, Const(true_ctor),
            Lam, nat, Lam, boolean, Const(false_ctor), Var(0),
            Lam, nat, Lam, Pi, nat, boolean, Lam, nat,
            App, App, App, App, rec, Lam, nat, boolean, Const(false_ctor),
            Lam, nat, Lam, boolean, App, Var(3), Var(1), Var(0), Var(1), Var(0),
        ]).then_some(NatResultType::Bool { family: family.name, false_ctor, true_ctor })
}

fn validate<'a>(view: &'a CheckedDeclView<'a>, head: NameId) -> Option<ValidatedNatOp<'a>> {
    let family = view.nat?;
    let recursor = view.recursor?;
    let def = view.definitions.definition(head)?;
    if !canonical_recursion(family, recursor) {
        return None;
    }
    let nat = Const(family.name);
    let [zero, succ] = family.ordered.map(Const);
    let rec = RecOne(recursor.name);
    let result = match def.op {
        NatOp::Add if addition(&def, nat, rec, succ) => NatResultType::Nat(family.name),
        NatOp::Mul => {
            let [prefix @ .., App, App, Const(helper), Var(0), Var(3), Var(0)] = def.value else {
                return None;
            };
            #[rustfmt::skip]
            let start = [
                Lam, nat, Lam, nat, App, App, App, App, rec, Lam, nat, nat, zero,
                Lam, nat, Lam, nat,
            ];
            if *helper == head || prefix != start || def.ty != [Pi, nat, Pi, nat, nat] {
                return None;
            }
            let add = view.definitions.definition(*helper)?;
            if !addition(&add, nat, rec, succ) {
                return None;
            }
            NatResultType::Nat(family.name)
        }
        NatOp::Beq => equality(&def, nat, rec, view.boolean?)?,
        _ => return None,
    };
    Some(ValidatedNatOp {
        origin: view,
        head,
        op: def.op,
        nat: family.name,
        result,
    })
}

pub(crate) fn authenticate<'a>(
    view: &'a CheckedDeclView<'a>,
    head: NameId,
) -> Result<ValidatedNatOp<'a>, CheckError> {
    validate(view, head).ok_or(CheckError::Unsupported("unverified native Nat operation"))
}
