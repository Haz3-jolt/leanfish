use super::CheckedGroup;
use crate::export::{Arena, Decoder, Expr, Level, LevelId, NameId};
use crate::term::Recursor;
use std::io::BufRead;

#[cfg_attr(kani, derive(kani::Arbitrary))]
pub(crate) struct CheckedNat([NameId; 3]);

impl CheckedNat {
    pub fn constants(&self) -> [NameId; 3] {
        self.0
    }
}

impl CheckedGroup {
    pub(crate) fn natural(
        &self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Option<CheckedNat> {
        self.recognize_nat(arena, |parent, text| {
            decoder
                .canonical
                .get(&(parent, crate::export::Component::Str(text.into())))
                .copied()
        })
    }

    fn recognize_nat(
        &self,
        arena: &Arena,
        named: impl Fn(NameId, &str) -> Option<NameId>,
    ) -> Option<CheckedNat> {
        let [family, zero, succ, rec] = self.0.as_slice() else {
            return None;
        };
        let is_nat = |id| {
            matches!(arena.get(id), Expr::Const { name, levels }
            if *name == family.name && levels.is_empty())
        };
        let Expr::Sort(level) = *arena.get(family.ty) else {
            return None;
        };
        let Expr::Pi { domain, body } = *arena.get(succ.ty) else {
            return None;
        };
        (matches!(rec.recursor, Some(Recursor::Direct))
            && family.params.is_empty()
            && zero.params.is_empty()
            && succ.params.is_empty()
            && matches!(arena.levels.get(level), Some(Level::Succ(LevelId::ZERO)))
            && is_nat(zero.ty)
            && is_nat(domain)
            && is_nat(body)
            && named(NameId(0), "Nat") == Some(family.name)
            && named(family.name, "zero") == Some(zero.name)
            && named(family.name, "succ") == Some(succ.name))
        .then_some(CheckedNat([family.name, zero.name, succ.name]))
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(8)]
fn natural_identity() {
    use crate::term::Signature;
    let mut arena = Arena::default();
    let one = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let type_one: bool = kani::any();
    let level = if type_one { one } else { LevelId::ZERO };
    let sort = arena.push(0, Expr::Sort(level)).unwrap();
    let targets: [NameId; 3] = kani::any();
    let mut constant = |index, name| {
        arena
            .push(
                index,
                Expr::Const {
                    name,
                    levels: Box::new([]),
                },
            )
            .unwrap()
    };
    let zero = constant(1, targets[0]);
    let domain = constant(2, targets[1]);
    let body = constant(3, targets[2]);
    let succ = arena.push(4, Expr::Pi { domain, body }).unwrap();
    let direct: bool = kani::any();
    let polymorphic: bool = kani::any();
    let signature = |name, ty| Signature {
        name: NameId(name),
        params: vec![],
        ty,
        inductive: None,
        body: None,
        recursor: None,
    };
    let mut family = signature(1, sort);
    if polymorphic {
        family.params.push(NameId(5));
    }
    let mut rec = signature(4, sort);
    rec.recursor = direct.then_some(Recursor::Direct);
    let group = CheckedGroup(vec![family, signature(2, zero), signature(3, succ), rec]);
    let canonical: [Option<NameId>; 3] = kani::any();
    let found = group.recognize_nat(&arena, |parent, text| match (parent.0, text) {
        (0, "Nat") => canonical[0],
        (1, "zero") => canonical[1],
        (1, "succ") => canonical[2],
        _ => None,
    });
    let names = [NameId(1), NameId(2), NameId(3)];
    let exact = type_one
        && !polymorphic
        && direct
        && targets == [NameId(1); 3]
        && canonical == names.map(Some);
    assert_eq!(found.map(|nat| nat.constants()), exact.then_some(names));
    kani::cover!(exact);
    kani::cover!(!exact && canonical == names.map(Some) && targets[1] != NameId(1));
}
