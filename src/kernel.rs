use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, apply, lookup};
use crate::term::{Arena, Expr, ExprId, Theorem};

pub fn check_theorem(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
    let expected = check_prop(arena, theorem.ty)?;
    if infer(arena, theorem.value)? != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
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
        Expr::App { .. } => Err(Unsupported("application in a type")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
    }
}

fn check_prop(arena: &Arena, mut ty: ExprId) -> Result<Vec<BinderType>, CheckError> {
    let mut context = LocalContext::new();
    loop {
        match *arena.get(ty) {
            Expr::Pi { domain, body } => {
                context.push(check_domain(&context, arena.get(domain))?);
                ty = body;
            }
            Expr::BVar(index) => {
                check_prop_var(&context, index)?;
                context.push(BinderType::Var(index));
                context.reverse();
                return Ok(context);
            }
            Expr::App { .. } => return Err(Unsupported("application in a type")),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn infer(arena: &Arena, mut value: ExprId) -> Result<Vec<BinderType>, CheckError> {
    enum Frame {
        Lambda,
        Function(ExprId),
        Argument(Vec<BinderType>, Option<usize>),
    }
    let mut context = LocalContext::new();
    let mut pending = Vec::new();
    'visit: loop {
        let mut ty = match *arena.get(value) {
            Expr::Lam { domain, body } => {
                context.push(check_domain(&context, arena.get(domain))?);
                pending.push(Frame::Lambda);
                value = body;
                continue;
            }
            Expr::App { function, argument } => {
                pending.push(Frame::Function(argument));
                value = function;
                continue;
            }
            Expr::BVar(index) => vec![lookup(&context, index).ok_or(Invalid("unbound variable"))?],
            Expr::Pi { .. } => return Err(Unsupported("product as a term")),
            Expr::Prop => return Err(Invalid("unexpected sort")),
        };
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Lambda => ty.push(context.pop().expect("lambda binder")),
                Frame::Function(argument) => {
                    if ty.len() < 2 {
                        return Err(Invalid("expected a function"));
                    }
                    let variable = match *arena.get(argument) {
                        Expr::BVar(index) => Some(index),
                        _ => None,
                    };
                    pending.push(Frame::Argument(ty, variable));
                    value = argument;
                    continue 'visit;
                }
                Frame::Argument(mut function, variable) => {
                    if function.last() == Some(&BinderType::Prop)
                        && ty == [BinderType::Prop]
                        && variable.is_none()
                    {
                        return Err(Unsupported("computed proposition argument"));
                    }
                    let length = apply(&mut function, &ty, variable)
                        .ok_or(Invalid("argument type mismatch"))?;
                    function.truncate(length);
                    ty = function;
                }
            }
        }
        return Ok(ty);
    }
}
