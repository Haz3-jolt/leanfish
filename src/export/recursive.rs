#[cfg(test)]
use super::Decoder;
#[cfg(any(test, kani))]
use super::NameId;
use super::{Arena, Expr, ExprId};
#[cfg(test)]
use crate::CheckError::Invalid;
#[cfg(test)]
use crate::term::Recursor;

pub(super) fn variable(arena: &Arena, actual: ExprId, slot: usize, depth: usize) -> bool {
    matches!(*arena.get(actual), Expr::BVar(index) if at_slot(index, slot, depth))
}

pub(super) fn at_slot(index: usize, slot: usize, depth: usize) -> bool {
    slot < depth && depth - 1 - slot == index
}
#[cfg(kani)]
#[kani::proof]
#[kani::unwind(3)]
fn direct_call_operand() {
    let mut arena = Arena::default();
    let index: usize = kani::any();
    let is_variable: bool = kani::any();
    let argument = if is_variable {
        Expr::BVar(index)
    } else {
        Expr::Const {
            name: NameId(2),
            levels: Box::new([]),
        }
    };
    let actual = arena.push(0, argument).unwrap();
    let depth: usize = kani::any();
    let slot: usize = kani::any();
    kani::assume(depth <= 19);
    let accepted = variable(&arena, actual, slot, depth);
    assert_eq!(
        accepted,
        is_variable && index < depth && depth - 1 - index == slot
    );
    kani::cover!(accepted && depth == 19);
    kani::cover!(!accepted && !is_variable);
    kani::cover!(!accepted && is_variable && index == 1 && depth == 4 && slot == 3);
}

#[test]
fn recursive_publication_is_atomic() {
    use crate::{Declarations, check_records, kernel::PrefixCache};
    let export = include_str!("../../tests/fixtures/recursive.ndjson");
    let unary = export.split_once("{\"in\":12,").unwrap().0;
    let run = |input: &str| {
        let mut declarations = Declarations::new();
        let result = check_records(
            &mut Decoder::new(input.as_bytes()),
            &mut PrefixCache::default(),
            &mut declarations,
        );
        (result, declarations)
    };
    let (result, members) = run(unary);
    result.unwrap();
    assert_eq!(members.len(), 4);
    for id in [1, 2, 3] {
        assert_eq!(members[&NameId(id)].recursor, None);
    }
    assert_eq!(members[&NameId(5)].recursor, Some(Recursor::Direct));
    let forged = unary.replace(r#""rhs":35"#, r#""rhs":24"#);
    let (result, members) = run(&forged);
    assert!(matches!(result, Err(Invalid(_))));
    assert!(members.is_empty());
    let (prefix, group) = unary.split_once("{\"inductive\":").unwrap();
    let prior = format!(
        "{prefix}{}\n{}\n{}\n",
        r#"{"in":12,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"ie":36,"sort":0}"#,
        r#"{"def":{"all":[12],"name":12,"type":0,"value":36,"levelParams":[],"safety":"safe","hints":"opaque"}}"#
    );
    let (result, before) = run(&prior);
    result.unwrap();
    assert!(before.contains_key(&NameId(5)));
    let (result, after) = run(&format!("{prior}{{\"inductive\":{group}"));
    assert_eq!(result, Err(Invalid("duplicate declaration name")));
    assert_eq!(after, before);
}
