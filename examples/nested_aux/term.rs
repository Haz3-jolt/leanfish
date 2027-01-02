use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct AuxId {
    scope: Rc<()>,
    slot: usize,
}

impl PartialEq for AuxId {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.scope, &other.scope) && self.slot == other.slot
    }
}

impl Eq for AuxId {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Head {
    Original(u32),
    Auxiliary(AuxId),
}

#[derive(Default)]
pub struct Scope(Rc<()>);

impl Scope {
    pub fn head(&self, slot: usize) -> Head {
        Head::Auxiliary(AuxId {
            scope: self.0.clone(),
            slot,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call<T> {
    pub head: Head,
    pub levels: Vec<u32>,
    pub args: Vec<T>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Sort(u32),
    Var(usize),
    Call(Call<Term>),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
}

pub fn exchange<'a, T: Eq>(
    input: &'a Call<T>,
    source: &Call<T>,
    target: Call<T>,
    arity: usize,
) -> Option<(Call<T>, &'a [T])> {
    if input.head != source.head || input.levels != source.levels {
        return None;
    }
    let tail = input.args.strip_prefix(source.args.as_slice())?;
    (tail.len() == arity).then_some((target, tail))
}

pub fn lift(index: usize, cutoff: usize, parameters: usize, by: usize) -> Option<usize> {
    if index < cutoff {
        Some(index)
    } else if index - cutoff < parameters {
        index.checked_add(by)
    } else {
        None
    }
}

pub fn parameter(index: usize, locals: usize, count: usize) -> Option<usize> {
    count
        .checked_sub(1)?
        .checked_sub(index.checked_sub(locals)?)
}

#[cfg(kani)]
#[kani::proof]
fn auxiliary_freshness() {
    let namespace = Scope::default();
    let first: usize = kani::any();
    let second: usize = kani::any();
    let name: u32 = kani::any();
    let left = namespace.head(first);
    let right = namespace.head(second);
    assert_ne!(left, Head::Original(name));
    assert_eq!(left == right, first == second);
    assert_ne!(left, Scope::default().head(first));
    kani::cover!(first == name as usize && first != second);
}

#[cfg(kani)]
#[kani::proof]
fn auxiliary_binder_shift() {
    let index: usize = kani::any();
    let locals: usize = kani::any();
    let count: usize = kani::any();
    let shift: usize = kani::any();
    kani::assume(locals <= 48 && count <= 48 && shift <= 48);
    let slot = parameter(index, locals, count);
    let actual = lift(index, locals, count, shift);
    if index < locals {
        assert_eq!(actual, Some(index));
        assert!(slot.is_none());
    } else if index < locals + count {
        let expected = locals + count - 1 - index;
        assert_eq!(slot, Some(expected));
        assert_eq!(actual, Some(index + shift));
        assert_eq!(parameter(actual.unwrap(), locals + shift, count), slot);
    } else {
        assert!(slot.is_none() && actual.is_none());
    }
    kani::cover!(index == 0 && locals == 1 && shift > 0);
    kani::cover!(index == 1 && locals == 1 && actual == Some(2));
    kani::cover!(index > 0 && actual.is_none());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn auxiliary_uniform_arguments() {
    let name: u32 = kani::any();
    let level: u32 = kani::any();
    let first: u8 = kani::any();
    let second: u8 = kani::any();
    let input = Call {
        head: Head::Original(kani::any()),
        levels: vec![kani::any()],
        args: vec![kani::any(), kani::any(), kani::any()],
    };
    let source = Call {
        head: Head::Original(name),
        levels: vec![level],
        args: vec![first, second],
    };
    let target = Call {
        head: Scope::default().head(0),
        levels: vec![],
        args: vec![],
    };
    let arity: usize = kani::any();
    let matches = input.head == Head::Original(name) && input.levels[0] == level && arity == 1;
    let actual = exchange(&input, &source, target, arity);
    assert_eq!(
        actual.is_some(),
        matches && input.args[0] == first && input.args[1] == second
    );
    kani::cover!(actual.is_some() && first != second);
    kani::cover!(matches && input.args[0] == second && input.args[1] == first && actual.is_none());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn auxiliary_inverse() {
    let scope = Scope::default();
    let original = Call::<u8> {
        head: Head::Original(kani::any()),
        levels: vec![kani::any()],
        args: vec![kani::any(), kani::any()],
    };
    let auxiliary = Call::<u8> {
        head: scope.head(1),
        levels: vec![kani::any()],
        args: vec![kani::any()],
    };
    let mut input = original.clone();
    input.args.push(kani::any());
    let (mut mapped, tail) = exchange(&input, &original, auxiliary.clone(), 1).unwrap();
    mapped.args.extend_from_slice(tail);
    assert_eq!(mapped.args[1], input.args[2]);
    let (mut restored, tail) = exchange(&mapped, &auxiliary, original.clone(), 1).unwrap();
    restored.args.extend_from_slice(tail);
    assert_eq!(restored, input);
    let slot: usize = kani::any();
    mapped.head = scope.head(slot);
    let inverse = exchange(&mapped, &auxiliary, original, 1);
    assert_eq!(inverse.is_some(), slot == 1);
    kani::cover!(slot == 1 && input.args[0] != input.args[1]);
    kani::cover!(slot != 1 && inverse.is_none());
}
