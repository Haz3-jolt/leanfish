use crate::CheckError::{self, Unsupported};
use crate::term::{Expr, ExprId};

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

pub(super) trait Conversion {
    fn view(&self, term: ExprId) -> Expr;
    fn intern(&mut self, expr: Expr) -> Result<ExprId, CheckError>;
    fn infer_pi(&mut self, term: ExprId) -> Result<Option<(ExprId, ExprId)>, CheckError>;
    fn convertible(
        &mut self,
        left: ExprId,
        right: ExprId,
        under: Option<ExprId>,
    ) -> Result<bool, CheckError>;
}

fn lift_index(index: usize, cutoff: usize) -> Result<usize, CheckError> {
    index
        .checked_add(usize::from(index >= cutoff))
        .ok_or(Unsupported("eta index overflow"))
}

fn lift(
    ctx: &mut impl Conversion,
    term: ExprId,
    cutoff: usize,
    remaining: &mut usize,
) -> Result<ExprId, CheckError> {
    *remaining = remaining
        .checked_sub(1)
        .ok_or(Unsupported("eta lift limit"))?;
    let expr = ctx.view(term);
    let lifted = match expr {
        Expr::Let { .. } | Expr::Proj { .. } => return Err(Unsupported("eta lift")),
        Expr::Text(_) | Expr::Nat(_) | Expr::Sort(_) | Expr::Const { .. } => return Ok(term),
        Expr::BVar(index) => Expr::BVar(lift_index(index, cutoff)?),
        Expr::App { function, argument } => Expr::App {
            function: lift(ctx, function, cutoff, remaining)?,
            argument: lift(ctx, argument, cutoff, remaining)?,
        },
        Expr::Pi { domain, body } | Expr::Lam { domain, body } => {
            let domain = lift(ctx, domain, cutoff, remaining)?;
            let body = lift(ctx, body, cutoff + 1, remaining)?;
            if matches!(expr, Expr::Pi { .. }) {
                Expr::Pi { domain, body }
            } else {
                Expr::Lam { domain, body }
            }
        }
    };
    ctx.intern(lifted)
}

pub(super) fn function_eta(
    ctx: &mut impl Conversion,
    left: ExprId,
    right: ExprId,
) -> Result<bool, CheckError> {
    let (lambda, body, neutral) = match (ctx.view(left), ctx.view(right)) {
        (Expr::Lam { body, .. }, Expr::BVar(_) | Expr::App { .. }) => (left, body, right),
        (Expr::BVar(_) | Expr::App { .. }, Expr::Lam { body, .. }) => (right, body, left),
        _ => return Ok(false),
    };
    let Some((domain, codomain)) = ctx.infer_pi(lambda)? else {
        return Ok(false);
    };
    let Some((other_domain, other_codomain)) = ctx.infer_pi(neutral)? else {
        return Ok(false);
    };
    if !ctx.convertible(domain, other_domain, None)?
        || !ctx.convertible(codomain, other_codomain, Some(domain))?
    {
        return Ok(false);
    }
    let mut remaining = 128;
    let function = lift(ctx, neutral, 0, &mut remaining)?;
    let argument = ctx.intern(Expr::BVar(0))?;
    let expanded = ctx.intern(Expr::App { function, argument })?;
    ctx.convertible(body, expanded, Some(domain))
}
