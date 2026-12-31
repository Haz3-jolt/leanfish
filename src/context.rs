#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderType {
    Prop,
    Var(usize),
}

pub type LocalContext = Vec<BinderType>;

pub fn lookup(context: &[BinderType], index: usize) -> Option<BinderType> {
    let shift = index.checked_add(1)?;
    let position = context.len().checked_sub(shift)?;
    Some(match context[position] {
        BinderType::Prop => BinderType::Prop,
        BinderType::Var(stored) => BinderType::Var(stored.checked_add(shift)?),
    })
}

#[cfg(kani)]
#[kani::proof]
fn lookup_selection_and_lift() {
    use BinderType::{Prop, Var};
    use std::convert::TryFrom;
    let entries: [BinderType; 8] = kani::any();
    let depth: usize = kani::any();
    kani::assume(depth <= entries.len());
    let index: usize = kani::any();
    let result = lookup(&entries[..depth], index);
    if index >= depth {
        kani::cover!(index == usize::MAX);
        assert_eq!(result, None);
        return;
    }
    match entries[depth - 1 - index] {
        Prop => {
            kani::cover!(true);
            assert_eq!(result, Some(Prop));
        }
        Var(stored) => {
            let lifted = stored as u128 + index as u128 + 1;
            kani::cover!(lifted > usize::MAX as u128);
            kani::cover!(depth == 8 && index == 6 && stored == 0);
            assert_eq!(result, usize::try_from(lifted).ok().map(Var));
        }
    }
}

#[test]
fn lookup_lifts_dependent_binder() {
    use BinderType::{Prop, Var};
    let mut context = LocalContext::from([Prop, Var(0)]);
    assert_eq!(lookup(&context, 0), Some(Var(1)));
    context.extend([Prop, Var(0)]);
    assert_eq!(lookup(&context, 2), Some(Var(3)));
    assert_eq!(lookup(&context, 3), Some(Prop));
    assert_eq!(lookup(&context, 4), None);
    assert_eq!(lookup(&context, usize::MAX), None);
    assert_eq!(lookup(&[Var(usize::MAX)], 0), None);
}
