use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, apply, instantiate};

pub(super) struct Budget(usize);

impl Budget {
    pub(super) fn new() -> Self {
        Self(4_000_000)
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
            [BinderType::Sort(_)] => self.body.ok_or(Unsupported("product as a binder domain")),
            _ => Err(Invalid("term used as a type")),
        }
    }

    pub(super) fn apply(mut self, argument: Self, budget: &mut Budget) -> Result<Self, CheckError> {
        budget.spend(self.ty.len())?;
        if argument.body.is_none()
            && let [domain] = argument.ty.as_slice()
            && self.ty.last() == Some(domain)
        {
            return Err(Unsupported("product as a beta argument"));
        }
        let length = apply(&mut self.ty, &argument.ty, argument.body)
            .ok_or(Invalid("argument type mismatch"))?;
        if let Some(body) = self.body {
            self.body = Some(
                instantiate(body, length - 1, argument.body)
                    .ok_or(Unsupported("beta index overflow"))?,
            );
        }
        self.ty.truncate(length);
        Ok(self)
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn checked_head_step() {
    use BinderType::{Sort, Var};
    let mut source: [BinderType; 4] = kani::any();
    let actual: [BinderType; 2] = kani::any();
    let length: usize = kani::any();
    let arity: usize = kani::any();
    kani::assume(length <= source.len() && arity <= actual.len());
    let mut function = Inferred {
        ty: source.to_vec(),
        body: kani::any(),
    };
    let mut argument = Inferred {
        ty: actual.to_vec(),
        body: kani::any(),
    };
    function.ty.truncate(length);
    argument.ty.truncate(arity);
    let body = function.body;
    let replacement = argument.body;
    let result = function.apply(argument, &mut Budget::new());
    let Some(replacement) = replacement else {
        kani::cover!(arity == 1 && length == 2 && actual[0] == source[1]);
        assert!(result.is_err());
        return;
    };
    if apply(&mut source[..length], &actual[..arity], Some(replacement)).is_none() {
        kani::cover!(arity == 1 && length == 2 && actual[0] != source[1]);
        assert!(result.is_err());
        return;
    }
    let depth = length - 2;
    let expected = match body {
        Some(Var(index)) if index > depth => Some(Var(index - 1)),
        Some(Var(index)) if index == depth => match replacement {
            Var(outer) => usize::try_from(outer as u128 + depth as u128).ok().map(Var),
            Sort(level) => Some(Sort(level)),
        },
        other => other,
    };
    kani::cover!(depth == 2 && body == Some(Var(2)) && expected == Some(Var(3)));
    kani::cover!(depth == 1 && body == Some(Var(0)) && replacement == Var(usize::MAX));
    kani::cover!(depth == 0 && body == Some(Var(0)) && replacement == Sort(0));
    kani::cover!(body.is_none());
    kani::cover!(body.is_some() && expected.is_none());
    assert_eq!(result.is_ok(), body.is_none() || expected.is_some());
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
