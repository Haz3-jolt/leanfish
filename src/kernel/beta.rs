use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, apply, instantiate};

pub(super) struct Budget(usize);

impl Budget {
    pub(super) const LIMIT: usize = 4_000_000;

    pub(super) fn new() -> Self {
        Self(Self::LIMIT)
    }

    pub(super) fn spend(&mut self, steps: usize) -> Result<(), CheckError> {
        self.0 = self
            .0
            .checked_sub(steps)
            .ok_or(Unsupported("beta work limit"))?;
        Ok(())
    }
}

pub(super) struct Inferred {
    pub(super) ty: Vec<BinderType>,
    pub(super) body: Option<BinderType>,
}

impl Inferred {
    pub(super) fn as_type(&self) -> Result<BinderType, CheckError> {
        match self.ty.as_slice() {
            [BinderType::Sort(_)] => self.body.ok_or(Unsupported("computed type body")),
            _ => Err(Invalid("term used as a type")),
        }
    }

    pub(super) fn apply(mut self, argument: Self) -> Result<Self, CheckError> {
        use BinderType::{Arrow, Sort};
        let replacement = argument.body.filter(|_| argument.ty.len() == 1);
        if replacement.is_none()
            && let [domain @ Sort(_)] = argument.ty.as_slice()
            && self.ty.last() == Some(domain)
        {
            return Err(Unsupported("computed type argument"));
        }
        if matches!(replacement, Some(Arrow(..)))
            && self.ty.iter().any(|entry| matches!(entry, Arrow(..)))
        {
            return Err(Unsupported("nested product substitution"));
        }
        let length = apply(&mut self.ty, &argument.ty, replacement)
            .ok_or(Invalid("argument type mismatch"))?;
        if let Some(body) = self.body {
            self.body = instantiate(body, length - 1, replacement);
            if self.body.is_none() && replacement.is_some() {
                return Err(Unsupported("beta body substitution"));
            }
        }
        self.ty.truncate(length);
        Ok(self)
    }
}

#[cfg(kani)]
fn arbitrary_prefix(mut ty: Vec<BinderType>) -> Inferred {
    let length: usize = kani::any();
    kani::assume(length <= ty.len());
    ty.truncate(length);
    Inferred {
        ty,
        body: kani::any(),
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn checked_head_step_short() {
    let mut source = [kani::any()];
    let function = arbitrary_prefix(source.to_vec());
    let argument = arbitrary_prefix(vec![kani::any(), kani::any()]);
    let length = function.ty.len();
    let replacement = argument.body.filter(|_| argument.ty.len() == 1);
    kani::cover!(length == 0);
    kani::cover!(length == 1);
    assert!(apply(&mut source[..length], &argument.ty, replacement).is_none());
    assert!(function.apply(argument).is_err());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn checked_head_step() {
    verify_step::<2>();
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn checked_head_step_under_binder() {
    verify_step::<3>();
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn checked_head_step_under_two_binders() {
    verify_step::<4>();
}

#[cfg(kani)]
fn verify_step<const SIZE: usize>() {
    use BinderType::{Arrow, Sort, Var};
    let mut source: [BinderType; SIZE] = kani::any();
    let actual: [BinderType; 2] = kani::any();
    let function = Inferred {
        ty: source.to_vec(),
        body: kani::any(),
    };
    let argument = arbitrary_prefix(actual.to_vec());
    let length = function.ty.len();
    let arity = argument.ty.len();
    let body = function.body;
    let replacement = argument.body.filter(|_| arity == 1);
    let result = function.apply(argument);
    if arity == 1
        && length >= 2
        && actual[0] == source[length - 1]
        && matches!(actual[0], Sort(_))
        && replacement.is_none()
    {
        kani::cover!(length == SIZE);
        assert!(result.is_err());
        return;
    }
    if matches!(replacement, Some(Arrow(..)))
        && source[..length]
            .iter()
            .any(|entry| matches!(entry, Arrow(..)))
    {
        assert!(result.is_err());
        return;
    }
    if apply(&mut source[..length], &actual[..arity], replacement).is_none() {
        kani::cover!(arity == 1 && length == SIZE && actual[0] != source[SIZE - 1]);
        assert!(result.is_err());
        return;
    }
    let depth = length - 2;
    let lifted = |index: usize| usize::try_from(index as u128 + depth as u128).ok();
    let edit = |index: usize| match index.cmp(&depth) {
        std::cmp::Ordering::Less => Some(Var(index)),
        std::cmp::Ordering::Greater => Some(Var(index - 1)),
        std::cmp::Ordering::Equal => match replacement? {
            Var(outer) => lifted(outer).map(Var),
            Sort(level) => Some(Sort(level)),
            Arrow(from, to) => Some(Arrow(lifted(from)?, lifted(to)?)),
        },
    };
    let expected = match body {
        Some(Var(index)) => edit(index),
        Some(Arrow(from, to)) => match (edit(from), edit(to)) {
            (Some(Var(left)), Some(Var(right))) => Some(Arrow(left, right)),
            _ => None,
        },
        other => other,
    };
    let unused = if depth == 0 { Sort(0) } else { Var(depth - 1) };
    kani::cover!(body == Some(Var(depth)) && expected == Some(Var(depth + 1)));
    kani::cover!(body == Some(unused) && replacement == Some(Var(usize::MAX)));
    kani::cover!(body == Some(Var(depth)) && expected == Some(Arrow(depth, depth + 1)));
    kani::cover!(body == Some(Var(depth)) && replacement == Some(Sort(0)));
    kani::cover!(
        body == Some(Var(depth))
            && replacement == Some(Var(usize::MAX))
            && expected.is_none() == (depth > 0)
    );
    kani::cover!(body.is_none());
    assert_eq!(
        result.is_ok(),
        body.is_none() || replacement.is_none() || expected.is_some()
    );
    if let Ok(reduced) = result {
        assert_eq!(reduced.ty.len(), length - 1);
        let index: usize = kani::any();
        if index < length - 1 {
            assert_eq!(reduced.ty[index], source[index]);
        }
        assert_eq!(reduced.body, expected);
        let is_type = depth == 0 && matches!(source[0], Sort(_));
        assert_eq!(reduced.as_type().ok(), expected.filter(|_| is_type));
    }
}
