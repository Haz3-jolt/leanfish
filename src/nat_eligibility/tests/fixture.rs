use super::*;
use std::collections::HashMap;

pub(super) const NAT: NameId = NameId(101);
pub(super) const ZERO: NameId = NameId(102);
pub(super) const SUCC: NameId = NameId(103);
pub(super) const REC: NameId = NameId(104);
pub(super) const BOOL: NameId = NameId(105);
pub(super) const FALSE: NameId = NameId(106);
pub(super) const TRUE: NameId = NameId(107);
pub(super) const ADD: NameId = NameId(108);
pub(super) const MUL: NameId = NameId(109);
pub(super) const BEQ: NameId = NameId(110);
pub(super) const LOR: NameId = NameId(111);

fn token(word: &str) -> Token {
    match word {
        "Lam" => Lam,
        "Pi" => Pi,
        "App" => App,
        "Type" => Type,
        "SortU" => SortU,
        "Nat" => Const(NAT),
        "Nat.zero" => Const(ZERO),
        "Nat.succ" => Const(SUCC),
        "Nat.rec.u" => RecU(REC),
        "Nat.rec.1" => RecOne(REC),
        "Bool" => Const(BOOL),
        "Bool.false" => Const(FALSE),
        "Bool.true" => Const(TRUE),
        "Control.add" => Const(ADD),
        index => Var(index.parse().unwrap()),
    }
}

pub(super) struct Fixture {
    pub terms: HashMap<&'static str, Vec<Token>>,
    pub add_op: NatOp,
    pub unchecked: Option<NameId>,
    pub unsafe_decl: Option<NameId>,
}

impl Fixture {
    pub fn new() -> Self {
        let terms = include_str!("../../../tests/fixtures/NatEligibility.txt")
            .lines()
            .map(|line| {
                let (key, term) = line.split_once(' ').unwrap();
                (key, term.split_whitespace().map(token).collect())
            })
            .collect();
        Self {
            terms,
            add_op: NatOp::Add,
            unchecked: None,
            unsafe_decl: None,
        }
    }

    pub fn view(&self) -> CheckedDeclView<'_> {
        let terms = &self.terms;
        CheckedDeclView {
            nat: Some(Family {
                name: NAT,
                ty: &terms["Nat"],
                ordered: [ZERO, SUCC],
                first: (ZERO, &terms["Nat.zero"]),
                second: (SUCC, &terms["Nat.succ"]),
            }),
            recursor: Some(Recursor {
                name: REC,
                owner: NAT,
                ty: &terms["Nat.rec"],
                rules: [
                    (ZERO, &terms["Nat.rec.zero"]),
                    (SUCC, &terms["Nat.rec.succ"]),
                ],
            }),
            boolean: Some(Family {
                name: BOOL,
                ty: &terms["Bool"],
                ordered: [FALSE, TRUE],
                first: (FALSE, &terms["Bool.false"]),
                second: (TRUE, &terms["Bool.true"]),
            }),
            definitions: self,
        }
    }

    pub fn replace_body(&mut self, target: &'static str, source: &str) {
        let value = self.terms[&format!("{source}.value")[..]].clone();
        *self.terms.get_mut(&format!("{target}.value")[..]).unwrap() = value;
    }

    pub fn denies(&self, head: NameId) {
        assert!(matches!(
            authenticate(&self.view(), head),
            Err(CheckError::Unsupported(_))
        ));
    }
}

impl CheckedDefinitions for Fixture {
    fn definition(&self, head: NameId) -> Option<Definition<'_>> {
        if self.unchecked == Some(head) || self.unsafe_decl == Some(head) {
            return None;
        }
        let (op, name) = match head {
            ADD => (self.add_op, "Control.add"),
            MUL => (NatOp::Mul, "Control.mul"),
            BEQ => (NatOp::Beq, "Control.beq"),
            LOR => (NatOp::Lor, "Control.sampled"),
            _ => return None,
        };
        Some(Definition {
            op,
            ty: self.terms.get(name)?,
            value: self.terms.get(&format!("{name}.value")[..])?,
        })
    }
}
