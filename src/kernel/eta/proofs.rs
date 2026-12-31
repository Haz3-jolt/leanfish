use super::*;
use crate::term::Arena;

#[kani::proof]
fn fresh_index() {
    let index: usize = kani::any();
    let cutoff: usize = kani::any();
    let result = lift_index(index, cutoff);
    if index < cutoff {
        kani::cover!(true);
        assert_eq!(result, Ok(index));
    } else if index == usize::MAX {
        kani::cover!(true);
        assert!(matches!(result, Err(Unsupported(_))));
    } else {
        kani::cover!(index == cutoff);
        let lifted = result.unwrap();
        assert!(lifted > cutoff);
        assert_eq!(lifted - 1, index);
    }
}

struct Model {
    lambda: ExprId,
    neutral: ExprId,
    body: ExprId,
    domains: [ExprId; 2],
    codomains: [ExprId; 2],
    lifted: ExprId,
    fresh: ExprId,
    expanded: ExprId,
    functions: [bool; 2],
    equal: [bool; 3],
    index: usize,
}

impl Conversion for Model {
    fn view(&self, term: ExprId) -> Expr {
        if term == self.lambda {
            Expr::Lam {
                domain: self.domains[0],
                body: self.body,
            }
        } else {
            assert_eq!(term, self.neutral);
            Expr::BVar(self.index)
        }
    }

    fn intern(&mut self, expr: Expr) -> Result<ExprId, CheckError> {
        match expr {
            Expr::BVar(0) => Ok(self.fresh),
            Expr::BVar(index) => {
                assert_eq!(index - 1, self.index);
                Ok(self.lifted)
            }
            Expr::App { function, argument } => {
                assert_eq!(function, self.lifted);
                assert_eq!(argument, self.fresh);
                Ok(self.expanded)
            }
            _ => unreachable!(),
        }
    }

    fn infer_pi(&mut self, term: ExprId) -> Result<Option<(ExprId, ExprId)>, CheckError> {
        assert!(term == self.lambda || term == self.neutral);
        let side = usize::from(term == self.neutral);
        Ok(self.functions[side].then_some((self.domains[side], self.codomains[side])))
    }

    fn convertible(
        &mut self,
        left: ExprId,
        right: ExprId,
        under: Option<ExprId>,
    ) -> Result<bool, CheckError> {
        if under.is_none() {
            assert_eq!(left, self.domains[0]);
            assert_eq!(right, self.domains[1]);
            return Ok(self.equal[0]);
        }
        assert_eq!(under, Some(self.domains[0]));
        if left == self.codomains[0] {
            assert_eq!(right, self.codomains[1]);
            return Ok(self.equal[1]);
        }
        assert_eq!(left, self.body);
        assert_eq!(right, self.expanded);
        Ok(self.equal[2])
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn typed_expansion() {
    let mut arena = Arena::default();
    let mut id = |index| arena.push(index, Expr::BVar(0)).unwrap();
    let mut ctx = Model {
        lambda: id(0),
        neutral: id(1),
        body: id(2),
        domains: [id(3), id(4)],
        codomains: [id(5), id(6)],
        lifted: id(7),
        fresh: id(8),
        expanded: id(9),
        functions: [kani::any(), kani::any()],
        equal: [kani::any(), kani::any(), kani::any()],
        index: kani::any(),
    };
    let reverse: bool = kani::any();
    let (left, right) = if reverse {
        (ctx.neutral, ctx.lambda)
    } else {
        (ctx.lambda, ctx.neutral)
    };
    let result = function_eta(&mut ctx, left, right);
    let typed = ctx.functions[0] && ctx.functions[1] && ctx.equal[0] && ctx.equal[1];
    if typed && ctx.index == usize::MAX {
        kani::cover!(true);
        assert!(matches!(result, Err(Unsupported(_))));
    } else {
        kani::cover!(result == Ok(true) && reverse);
        kani::cover!(result == Ok(true) && !reverse);
        kani::cover!(typed && !ctx.equal[2]);
        assert_eq!(result, Ok(typed && ctx.equal[2]));
    }
}
