use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, apply, lookup};
use crate::level::Scope;
use crate::term::{Arena, Expr, ExprId, NameId, Theorem};
use std::collections::HashMap;

type Declarations = HashMap<NameId, Theorem>;

pub fn check_theorem(
    arena: &Arena,
    theorem: &Theorem,
    declarations: &Declarations,
) -> Result<(), CheckError> {
    let mut scope = Scope::new(&arena.levels, &theorem.params)?;
    let mut context = LocalContext::new();
    let mut ty = theorem.ty;
    let mut value = theorem.value;
    while let (
        Expr::Pi { domain, body },
        Expr::Lam {
            domain: annotation,
            body: proof,
        },
    ) = (arena.get(ty), arena.get(value))
    {
        if domain != annotation {
            break;
        }
        let binder = check_domain(arena, &mut context, *domain, &mut scope)?;
        context.push(binder);
        ty = *body;
        value = *proof;
    }
    let expected = check_prop(arena, ty, &mut context, &mut scope)?;
    if infer(arena, value, context, &mut scope, declarations)? != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
}

fn type_universe(context: &LocalContext, index: usize) -> Result<usize, CheckError> {
    match lookup(context, index) {
        Some(BinderType::Sort(universe)) => Ok(universe),
        Some(_) => Err(Invalid("term used as a type")),
        None => Err(Invalid("unbound proposition variable")),
    }
}

#[cfg(test)]
thread_local! {
    static DOMAIN_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn check_domain(
    arena: &Arena,
    context: &mut LocalContext,
    expr: ExprId,
    scope: &mut Scope,
) -> Result<BinderType, CheckError> {
    #[cfg(test)]
    DOMAIN_CHECKS.set(DOMAIN_CHECKS.get() + 1);
    match *arena.get(expr) {
        Expr::Sort(level) => Ok(BinderType::Sort(scope.sort(level)?)),
        Expr::BVar(index) => {
            type_universe(context, index)?;
            Ok(BinderType::Var(index))
        }
        Expr::Pi { domain, body } => {
            let (&Expr::BVar(from), &Expr::BVar(to)) = (arena.get(domain), arena.get(body)) else {
                return Err(Unsupported("general product domain"));
            };
            if type_universe(context, from)? != 0 {
                return Err(Unsupported("non-propositional product domain"));
            }
            context.push(BinderType::Var(from));
            let universe = type_universe(context, to);
            context.pop();
            if universe? != 0 {
                return Err(Unsupported("non-propositional product body"));
            }
            Ok(BinderType::Arrow(
                from,
                to.checked_sub(1).ok_or(Invalid("dependent proof"))?,
            ))
        }
        Expr::Const { .. } => Err(Invalid("theorem used as a type")),
        Expr::App { .. } => Err(Unsupported("application in a type")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
    }
}

fn check_prop(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope,
) -> Result<Vec<BinderType>, CheckError> {
    let prefix = context.len();
    loop {
        match *arena.get(ty) {
            Expr::Pi { domain, body } => {
                let binder = check_domain(arena, context, domain, scope)?;
                context.push(binder);
                ty = body;
            }
            Expr::BVar(index) => {
                if type_universe(context, index)? != 0 {
                    return Err(Invalid("expected a proposition"));
                }
                context.push(BinderType::Var(index));
                return Ok(context.drain(prefix..).rev().collect());
            }
            Expr::App { .. } => return Err(Unsupported("application in a type")),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn expand_result(ty: &mut Vec<BinderType>) -> Result<(), CheckError> {
    if let BinderType::Arrow(from, to) = ty[0] {
        ty[0] = BinderType::Var(from);
        ty.insert(
            0,
            BinderType::Var(to.checked_add(1).ok_or(Invalid("index overflow"))?),
        );
    }
    Ok(())
}

fn infer(
    arena: &Arena,
    mut value: ExprId,
    mut context: LocalContext,
    scope: &mut Scope,
    declarations: &Declarations,
) -> Result<Vec<BinderType>, CheckError> {
    enum Frame {
        Lambda,
        Function(ExprId),
        Argument(Vec<BinderType>),
    }
    let mut pending = Vec::new();
    'visit: loop {
        let mut replacement = None;
        let mut ty = match *arena.get(value) {
            Expr::Lam { domain, body } => {
                let binder = check_domain(arena, &mut context, domain, scope)?;
                context.push(binder);
                pending.push(Frame::Lambda);
                value = body;
                continue;
            }
            Expr::App { function, argument } => {
                pending.push(Frame::Function(argument));
                value = function;
                continue;
            }
            Expr::BVar(index) => {
                replacement = Some(BinderType::Var(index));
                let mut ty = vec![lookup(&context, index).ok_or(Invalid("unbound variable"))?];
                expand_result(&mut ty)?;
                ty
            }
            Expr::Const { name, ref levels } => {
                let theorem = declarations.get(&name).ok_or(Invalid("unknown theorem"))?;
                scope.with_arguments(&theorem.params, levels, |instance| {
                    check_prop(arena, theorem.ty, &mut LocalContext::new(), instance)
                })?
            }
            Expr::Pi { .. } => {
                replacement = Some(check_domain(arena, &mut context, value, scope)?);
                vec![BinderType::Sort(0)]
            }
            Expr::Sort(level) => vec![BinderType::Sort(scope.sort_type(level)?)],
        };
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Lambda => ty.push(context.pop().expect("lambda binder")),
                Frame::Function(argument) => {
                    if ty.len() < 2 {
                        return Err(Invalid("expected a function"));
                    }
                    pending.push(Frame::Argument(ty));
                    value = argument;
                    continue 'visit;
                }
                Frame::Argument(mut function) => {
                    if let [domain @ BinderType::Sort(_)] = ty.as_slice()
                        && function.last() == Some(domain)
                        && replacement.is_none()
                    {
                        return Err(Unsupported("computed type argument"));
                    }
                    if matches!(replacement, Some(BinderType::Arrow(..)))
                        && function
                            .iter()
                            .any(|entry| matches!(entry, BinderType::Arrow(..)))
                    {
                        return Err(Unsupported("nested product substitution"));
                    }
                    let length = apply(&mut function, &ty, replacement)
                        .ok_or(Invalid("argument type mismatch"))?;
                    function.truncate(length);
                    expand_result(&mut function)?;
                    ty = function;
                }
            }
            replacement = None;
        }
        return Ok(ty);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_domains_checked_once() {
        DOMAIN_CHECKS.set(0);
        crate::check_export(&include_bytes!("../tests/fixtures/identity.ndjson")[..]).unwrap();
        assert_eq!(DOMAIN_CHECKS.get(), 2);
    }

    fn separate(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
        let mut scope = Scope::new(&arena.levels, &theorem.params)?;
        let expected = check_prop(arena, theorem.ty, &mut LocalContext::new(), &mut scope)?;
        if infer(
            arena,
            theorem.value,
            LocalContext::new(),
            &mut scope,
            &Declarations::new(),
        )? != expected
        {
            return Err(Invalid("proof type mismatch"));
        }
        Ok(())
    }

    #[test]
    fn paired_binders_match_separate_walks() {
        use Expr::{App, BVar, Lam, Pi, Sort};
        let mut arena = Arena::default();
        let mut next = 0;
        let mut add = |expr| {
            let id = arena.push(next, expr).unwrap();
            next += 1;
            id
        };
        let prop = add(Sort(crate::level::LevelId::ZERO));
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
                    params: Vec::new(),
                    ty,
                    value,
                };
                assert_eq!(
                    check_theorem(&arena, &theorem, &Declarations::new()),
                    separate(&arena, &theorem),
                    "{theorem:?}"
                );
            }
        }
    }
}
