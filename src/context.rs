#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderType {
    Sort(usize),
    Var(usize),
    Arrow(usize, usize),
}

pub type LocalContext = Vec<BinderType>;

fn lift(component: BinderType, shift: usize) -> Option<BinderType> {
    Some(match component {
        BinderType::Sort(level) => BinderType::Sort(level),
        BinderType::Var(stored) => BinderType::Var(stored.checked_add(shift)?),
        BinderType::Arrow(from, to) => {
            BinderType::Arrow(from.checked_add(shift)?, to.checked_add(shift)?)
        }
    })
}

pub fn lookup(context: &[BinderType], index: usize) -> Option<BinderType> {
    let shift = index.checked_add(1)?;
    lift(context[context.len().checked_sub(shift)?], shift)
}

pub fn instantiate(
    component: BinderType,
    depth: usize,
    replacement: Option<BinderType>,
) -> Option<BinderType> {
    use BinderType::{Arrow, Sort, Var};
    let substitute = |index: usize| match index.cmp(&depth) {
        std::cmp::Ordering::Less => Some(Var(index)),
        std::cmp::Ordering::Greater => Some(Var(index - 1)),
        std::cmp::Ordering::Equal => lift(replacement?, depth),
    };
    Some(match component {
        Sort(level) => Sort(level),
        Var(index) => substitute(index)?,
        Arrow(from, to) => {
            let (Var(left), Var(right)) = (substitute(from)?, substitute(to)?) else {
                return None;
            };
            Arrow(left, right)
        }
    })
}

pub fn apply(
    function: &mut [BinderType],
    argument: &[BinderType],
    replacement: Option<BinderType>,
) -> Option<usize> {
    use BinderType::{Arrow, Sort, Var};
    let (domain, codomain) = function.split_last_mut()?;
    let matches = match *domain {
        Arrow(from, to) => argument == [Var(to.checked_add(1)?), Var(from)],
        _ => argument == [*domain],
    };
    if codomain.is_empty() || !matches {
        return None;
    }
    let actual = replacement.filter(|value| match value {
        Arrow(..) => *domain == Sort(0),
        Var(_) | Sort(_) => matches!(domain, Sort(_)),
    });
    for (depth, component) in codomain.iter_mut().rev().enumerate() {
        *component = instantiate(*component, depth, actual)?;
    }
    Some(codomain.len())
}

#[cfg(kani)]
#[kani::proof]
fn lookup_selection_and_lift() {
    use BinderType::{Arrow, Sort, Var};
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
        Arrow(from, to) => {
            let lift = |value: usize| usize::try_from(value as u128 + index as u128 + 1).ok();
            assert_eq!(
                result,
                lift(from)
                    .zip(lift(to))
                    .map(|(left, right)| Arrow(left, right))
            );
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
#[kani::solver(minisat)]
#[kani::unwind(6)]
fn application_and_substitution() {
    let length: usize = kani::any();
    kani::assume(length <= 5);
    check_application(length, 2);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn short_application_and_substitution() {
    for length in 0..=4 {
        check_application(length, 2);
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn full_application_and_substitution() {
    check_application(5, 5);
}

#[cfg(kani)]
fn check_application(length: usize, mismatch_length: usize) {
    use BinderType::{Arrow, Sort, Var};
    use std::convert::TryFrom;
    let source = [
        kani::any(),
        kani::any(),
        kani::any(),
        kani::any(),
        kani::any(),
    ];
    let argument = [kani::any(), kani::any()];
    let arity: usize = kani::any();
    kani::assume(arity <= argument.len());
    let replacement: Option<BinderType> = kani::any();
    let mut function = source;
    let result = apply(&mut function[..length], &argument[..arity], replacement);
    let matches = length >= 2
        && match (source[length - 1], argument) {
            (Arrow(from, to), [Var(body), Var(domain)]) => {
                arity == 2 && from == domain && body as u128 == to as u128 + 1
            }
            (Arrow(..), _) => false,
            (domain, _) => arity == 1 && argument[0] == domain,
        };
    if !matches {
        kani::cover!(
            length == mismatch_length && arity == 1 && argument[0] != source[mismatch_length - 1]
        );
        assert_eq!(result, None);
        return;
    }
    let mut substituted = false;
    let mut lowered = false;
    let mut preserved = false;
    for position in 0..source.len() - 1 {
        if position == length - 1 {
            break;
        }
        let depth = length - 2 - position;
        let lifted = |value: usize| usize::try_from(value as u128 + depth as u128).ok();
        let index_after = |index: usize| {
            if index != depth {
                return Some(index - usize::from(index > depth));
            }
            match (argument[0], replacement) {
                (Sort(_), Some(Var(value))) => lifted(value),
                _ => None,
            }
        };
        let expected = match source[position] {
            Sort(level) => Sort(level),
            Arrow(from, to) => {
                let (Some(left), Some(right)) = (index_after(from), index_after(to)) else {
                    assert_eq!(result, None);
                    return;
                };
                Arrow(left, right)
            }
            Var(index) if index < depth => {
                preserved = true;
                Var(index)
            }
            Var(index) if index > depth => {
                lowered = true;
                Var(index - 1)
            }
            Var(_) if matches!((argument[0], replacement), (Sort(_), Some(Sort(_)))) => {
                kani::cover!(depth >= 2);
                replacement.unwrap()
            }
            Var(_) if matches!((argument[0], replacement), (Sort(0), Some(Arrow(..)))) => {
                let Some(Arrow(from, to)) = replacement else {
                    unreachable!()
                };
                let (Some(left), Some(right)) = (lifted(from), lifted(to)) else {
                    assert_eq!(result, None);
                    return;
                };
                kani::cover!(depth > 0 && result.is_some());
                Arrow(left, right)
            }
            Var(index) => {
                let Some(value) = index_after(index) else {
                    kani::cover!(matches!(
                        (argument[0], replacement),
                        (Sort(_), Some(Var(_)))
                    ));
                    assert_eq!(result, None);
                    return;
                };
                substituted |= depth >= 2;
                Var(value)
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
