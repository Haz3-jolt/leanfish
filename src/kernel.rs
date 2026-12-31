use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, apply, lookup};
use crate::term::{Arena, Expr, ExprId, Theorem};

pub fn check_theorem(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
    let mut context = LocalContext::new();
    let mut ty = theorem.ty;
    let mut value = theorem.value;
    while let (
        Expr::Pi { domain, body },
        Expr::Lam {
            domain: annotation,
            body: proof,
        },
    ) = (*arena.get(ty), *arena.get(value))
    {
        if domain != annotation {
            break;
        }
        context.push(check_domain(&context, arena.get(domain))?);
        ty = body;
        value = proof;
    }
    let expected = check_prop(arena, ty, &mut context)?;
    if infer(arena, value, context)? != expected {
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

#[cfg(test)]
thread_local! {
    static DOMAIN_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn check_domain(context: &LocalContext, expr: &Expr) -> Result<BinderType, CheckError> {
    #[cfg(test)]
    DOMAIN_CHECKS.set(DOMAIN_CHECKS.get() + 1);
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

fn check_prop(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
) -> Result<Vec<BinderType>, CheckError> {
    let prefix = context.len();
    loop {
        match *arena.get(ty) {
            Expr::Pi { domain, body } => {
                context.push(check_domain(context, arena.get(domain))?);
                ty = body;
            }
            Expr::BVar(index) => {
                check_prop_var(context, index)?;
                context.push(BinderType::Var(index));
                return Ok(context.drain(prefix..).rev().collect());
            }
            Expr::App { .. } => return Err(Unsupported("application in a type")),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn infer(
    arena: &Arena,
    mut value: ExprId,
    mut context: LocalContext,
) -> Result<Vec<BinderType>, CheckError> {
    enum Frame {
        Lambda,
        Function(ExprId),
        Argument(Vec<BinderType>, Option<usize>),
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::NameId;

    #[test]
    fn shared_domains_checked_once() {
        DOMAIN_CHECKS.set(0);
        crate::check_export(&include_bytes!("../tests/fixtures/identity.ndjson")[..]).unwrap();
        assert_eq!(DOMAIN_CHECKS.get(), 2);
    }

    fn separate(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
        let expected = check_prop(arena, theorem.ty, &mut LocalContext::new())?;
        if infer(arena, theorem.value, LocalContext::new())? != expected {
            return Err(Invalid("proof type mismatch"));
        }
        Ok(())
    }

    #[test]
    fn paired_binders_match_separate_walks() {
        use Expr::{App, BVar, Lam, Pi, Prop};
        let mut arena = Arena::default();
        let mut next = 0;
        let mut add = |expr| {
            let id = arena.push(next, expr).unwrap();
            next += 1;
            id
        };
        let prop = add(Prop);
        let newest = add(BVar(0));
        let alias = add(BVar(0));
        let outer = add(BVar(1));
        let escaped = add(BVar(2));
        let product = add(Pi {
            domain: outer,
            body: escaped,
        });
        let lambda = add(Lam {
            domain: outer,
            body: newest,
        });
        let app = add(App {
            function: lambda,
            argument: newest,
        });
        let choices = [prop, newest, alias, outer, escaped, product, lambda, app];
        let mut types = Vec::new();
        let mut proofs = Vec::new();
        for domain in choices {
            for body in choices {
                let ty = add(Pi { domain, body });
                let value = add(Lam { domain, body });
                types.push(add(Pi {
                    domain: prop,
                    body: ty,
                }));
                proofs.push(add(Lam {
                    domain: prop,
                    body: value,
                }));
            }
        }
        for ty in types {
            for &value in &proofs {
                let theorem = Theorem {
                    name: NameId(1),
                    ty,
                    value,
                };
                assert_eq!(
                    check_theorem(&arena, &theorem),
                    separate(&arena, &theorem),
                    "{theorem:?}"
                );
            }
        }
    }
}
