use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, lookup};
use crate::term::{Arena, Expr, ExprId, Theorem};

pub fn check_theorem(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
    check_prop(arena, theorem.ty)?;
    check_proof(arena, theorem.value, theorem.ty)
}

fn check_prop_var(context: &LocalContext, index: usize) -> Result<(), CheckError> {
    match lookup(context, index) {
        Some(BinderType::Prop) => Ok(()),
        Some(BinderType::Var(_)) => Err(Invalid("proof used as a proposition")),
        None => Err(Invalid("unbound proposition variable")),
    }
}

fn check_domain(context: &LocalContext, expr: &Expr) -> Result<BinderType, CheckError> {
    match *expr {
        Expr::Prop => Ok(BinderType::Prop),
        Expr::BVar(index) => {
            check_prop_var(context, index)?;
            Ok(BinderType::Var(index))
        }
        Expr::Pi { .. } => Err(Unsupported("product as a binder domain")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
    }
}

fn check_prop(arena: &Arena, mut ty: ExprId) -> Result<(), CheckError> {
    let mut context = LocalContext::new();
    loop {
        match *arena.get(ty) {
            Expr::Pi { domain, body } => {
                context.push(check_domain(&context, arena.get(domain))?);
                ty = body;
            }
            Expr::BVar(index) => return check_prop_var(&context, index),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn check_proof(arena: &Arena, mut value: ExprId, mut ty: ExprId) -> Result<(), CheckError> {
    let mut context = LocalContext::new();
    loop {
        match (*arena.get(value), *arena.get(ty)) {
            (
                Expr::Lam { domain, body },
                Expr::Pi {
                    domain: expected,
                    body: result,
                },
            ) => {
                let annotation = check_domain(&context, arena.get(domain))?;
                if annotation != check_domain(&context, arena.get(expected))? {
                    return Err(Invalid("lambda domain mismatch"));
                }
                context.push(annotation);
                value = body;
                ty = result;
            }
            (Expr::BVar(index), Expr::BVar(expected)) => {
                let actual = lookup(&context, index).ok_or(Invalid("unbound proof variable"))?;
                return if actual == BinderType::Var(expected) {
                    Ok(())
                } else {
                    Err(Invalid("proof type mismatch"))
                };
            }
            _ => return Err(Invalid("proof does not match proposition")),
        }
    }
}
