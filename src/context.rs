#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderType {
    Sort(usize),
    Var(usize),
}

pub type LocalContext = Vec<BinderType>;

pub fn lookup(context: &[BinderType], index: usize) -> Option<BinderType> {
    let shift = index.checked_add(1)?;
    let position = context.len().checked_sub(shift)?;
    Some(match context[position] {
        BinderType::Sort(level) => BinderType::Sort(level),
        BinderType::Var(stored) => BinderType::Var(stored.checked_add(shift)?),
    })
}

pub fn instantiate(
    component: BinderType,
    depth: usize,
    replacement: Option<BinderType>,
) -> Option<BinderType> {
    use BinderType::{Sort, Var};
    Some(match component {
        Var(index) if index == depth => match replacement? {
            Var(actual) => Var(actual.checked_add(depth)?),
            Sort(level) => Sort(level),
        },
        Var(index) if index > depth => Var(index - 1),
        other => other,
    })
}

pub fn apply(
    function: &mut [BinderType],
    argument: &[BinderType],
    replacement: Option<BinderType>,
) -> Option<usize> {
    let (domain, codomain) = function.split_last_mut()?;
    if codomain.is_empty() || argument != [*domain] {
        return None;
    }
    let actual = replacement.filter(|_| matches!(domain, BinderType::Sort(_)));
    for (depth, component) in codomain.iter_mut().rev().enumerate() {
        *component = instantiate(*component, depth, actual)?;
    }
    Some(codomain.len())
}

#[cfg(kani)]
#[kani::proof]
fn lookup_selection_and_lift() {
    use BinderType::{Sort, Var};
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
        Sort(level) => {
            kani::cover!(true);
            assert_eq!(result, Some(Sort(level)));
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
    use BinderType::{Sort, Var};
    let mut context = LocalContext::from([Sort(1), Var(0)]);
    assert_eq!(lookup(&context, 0), Some(Var(1)));
    context.extend([Sort(0), Var(0)]);
    assert_eq!(lookup(&context, 2), Some(Var(3)));
    assert_eq!(lookup(&context, 3), Some(Sort(1)));
    assert_eq!(lookup(&context, 4), None);
    assert_eq!(lookup(&context, usize::MAX), None);
    assert_eq!(lookup(&[Var(usize::MAX)], 0), None);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn application_and_substitution() {
    use BinderType::{Sort, Var};
    use std::convert::TryFrom;
    let source: [BinderType; 5] = kani::any();
    let argument: [BinderType; 2] = kani::any();
    let length: usize = kani::any();
    let arity: usize = kani::any();
    kani::assume(length <= source.len() && arity <= argument.len());
    let replacement: Option<BinderType> = kani::any();
    let mut function = source;
    let result = apply(&mut function[..length], &argument[..arity], replacement);
    if length < 2 || arity != 1 || argument[0] != source[length - 1] {
        kani::cover!(length == 2 && arity == 1 && argument[0] != source[1]);
        assert_eq!(result, None);
        return;
    }
    let mut substituted = false;
    let mut lowered = false;
    let mut preserved = false;
    for position in 0..length - 1 {
        let depth = length - 2 - position;
        let expected = match source[position] {
            Sort(level) => Sort(level),
            Var(index) if index < depth => {
                preserved = true;
                Var(index)
            }
            Var(index) if index > depth => {
                lowered = true;
                Var(index - 1)
            }
            Var(_) if matches!(argument[0], Sort(_)) && matches!(replacement, Some(Sort(_))) => {
                kani::cover!(depth >= 2);
                replacement.unwrap()
            }
            Var(_) => {
                let (Sort(_), Some(Var(index))) = (argument[0], replacement) else {
                    assert_eq!(result, None);
                    return;
                };
                let lifted = index as u128 + depth as u128;
                let Ok(replacement) = usize::try_from(lifted) else {
                    kani::cover!(true);
                    assert_eq!(result, None);
                    return;
                };
                substituted |= depth >= 2;
                Var(replacement)
            }
        };
        if result.is_some() {
            assert_eq!(function[position], expected);
        }
    }
    kani::cover!(substituted && lowered && preserved);
    kani::cover!(matches!(argument[0], Var(_)) && lowered && replacement.is_none());
    assert_eq!(result, Some(length - 1));
}
