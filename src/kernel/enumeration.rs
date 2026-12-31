use super::{Frame, infer_variable, type_universe};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::context::BinderType;
use crate::level::{Level, LevelId, Scope};
use crate::term::{Arena, EnumerationRecursor, Expr, ExprId, Recursor, Theorem};

fn forwarded_head(arena: &Arena, mut ty: ExprId, mut value: ExprId) -> Option<ExprId> {
    let mut depth = 0;
    while let Expr::Lam { domain, body } = *arena.get(value) {
        let Expr::Pi {
            domain: expected,
            body: codomain,
        } = *arena.get(ty)
        else {
            return None;
        };
        if domain != expected {
            return None;
        }
        depth += 1;
        ty = codomain;
        value = body;
    }
    for index in 0..depth {
        let Expr::App { function, argument } = *arena.get(value) else {
            return None;
        };
        if *arena.get(argument) != Expr::BVar(index) {
            return None;
        }
        value = function;
    }
    Some(value)
}

pub(super) fn forwards(arena: &Arena, decl: &Theorem, declarations: &Declarations) -> bool {
    let Some(head) = forwarded_head(arena, decl.ty, decl.value) else {
        return false;
    };
    let Expr::Const { name, levels } = arena.get(head) else {
        return false;
    };
    let Some(signature) = declarations.get(name) else {
        return false;
    };
    matches!(signature.recursor, Some(Recursor::Enumeration(_)))
        && signature.ty == decl.ty
        && signature.params == decl.params
        && levels.len() == signature.params.len()
        && levels.iter().zip(&signature.params).all(|(&level, &param)| {
            matches!(arena.levels.get(level), Some(Level::Param(actual)) if actual == param)
        })
}

fn arguments<Arg>(stack: &[Arg], count: usize) -> Option<(&Arg, &[Arg], &Arg)> {
    let (motive, rest) = stack.split_last()?;
    let (outer, reversed) = rest.split_at_checked(rest.len().checked_sub(count)?)?;
    Some((motive, reversed, outer.last()?))
}

fn branch<'a, Arg, Name: Eq>(
    constructors: &[Name],
    reversed: &'a [Arg],
    major: &Name,
) -> Option<&'a Arg> {
    let tag = constructors.iter().position(|name| name == major)?;
    reversed.iter().rev().nth(tag)
}

const PARTIAL: CheckError = Unsupported("partial enumeration recursor");

pub(super) fn reduce(
    arena: &Arena,
    context: &[BinderType],
    scope: &mut Scope,
    recursor: &EnumerationRecursor,
    levels: &[LevelId],
    pending: &mut Vec<Frame>,
) -> Result<ExprId, CheckError> {
    let argument = |frame: &Frame| match frame {
        Frame::Function(id, 0) => Ok(*id),
        Frame::Function(..) => Err(Unsupported("enumeration argument under let")),
        _ => Err(PARTIAL),
    };
    let count = recursor.constructors.len();
    let (motive, minors, major) = arguments(pending, count).ok_or(PARTIAL)?;
    let motive = argument(motive)?;
    let major = argument(major)?;
    for minor in minors {
        argument(minor)?;
    }
    let [target] = levels else {
        return Err(Unsupported("small enumeration elimination"));
    };
    let Expr::Const { name, levels } = arena.get(major) else {
        return Err(Unsupported("neutral or computed enumeration major"));
    };
    let selected = branch(&recursor.constructors, minors, name)
        .ok_or(Unsupported("not an enumeration constructor"))?;
    if !levels.is_empty() {
        return Err(Invalid("enumeration constructor universe arity"));
    }
    let Expr::Lam { domain, body } = *arena.get(motive) else {
        return Err(Unsupported("enumeration motive"));
    };
    if !matches!(arena.get(domain), Expr::Const { name, levels } if *name == recursor.family && levels.is_empty())
    {
        return Err(Unsupported("enumeration motive domain"));
    }
    let (expected, universe) = match *arena.get(body) {
        Expr::Sort(level) => (
            BinderType::Sort(scope.sort(level)?),
            scope.sort_type(level)?,
        ),
        Expr::BVar(index) if index > 0 => {
            let outer = index - 1;
            (BinderType::Var(outer), type_universe(context, outer)?)
        }
        _ => return Err(Unsupported("dependent or computed enumeration motive")),
    };
    if universe != scope.sort(*target)? {
        return Err(Invalid("enumeration elimination universe"));
    }
    for minor in minors {
        let Expr::BVar(index) = *arena.get(argument(minor)?) else {
            return Err(Unsupported("computed enumeration minor"));
        };
        if infer_variable(context, index)? != expected {
            return Err(Invalid("enumeration minor type"));
        }
    }
    let result = argument(selected)?;
    pending.truncate(pending.len() - count - 2);
    Ok(result)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn enumeration_forwarding() {
    use crate::term::model_expr_id as id;
    let domains: [u32; 2] = kani::any();
    let indices: [usize; 2] = kani::any();
    let arena = Arena::model(vec![
        Expr::Sort(LevelId::ZERO),
        Expr::Pi {
            domain: id(0),
            body: id(0),
        },
        Expr::Pi {
            domain: id(1),
            body: id(1),
        },
        Expr::BVar(indices[0]),
        Expr::BVar(indices[1]),
        Expr::App {
            function: id(0),
            argument: id(3),
        },
        Expr::App {
            function: id(5),
            argument: id(4),
        },
        Expr::Lam {
            domain: id(domains[1]),
            body: id(6),
        },
        Expr::Lam {
            domain: id(domains[0]),
            body: id(7),
        },
    ]);
    let annotated = domains[0] == 1 && domains[1] == 0;
    let valid = annotated && indices[0] == 1 && indices[1] == 0;
    assert_eq!(forwarded_head(&arena, id(2), id(8)), valid.then_some(id(0)));
    assert_eq!(forwarded_head(&arena, id(2), id(0)), Some(id(0)));
    kani::cover!(valid);
    kani::cover!(annotated && indices[0] == 0 && indices[1] == 1);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn enumeration_application() {
    let stack: [u32; 6] = kani::any();
    let length: usize = kani::any();
    let count: usize = kani::any();
    kani::assume(length <= 6 && (count == 0 || count == 2 || count == 3));
    let Some((motive, minors, major)) = arguments(&stack[..length], count) else {
        assert!(length < count + 2);
        kani::cover!(length == 3 && count == 2);
        return;
    };
    assert!(length >= count + 2);
    assert_eq!(*motive, stack[length - 1]);
    assert_eq!(*major, stack[length - count - 2]);
    assert_eq!(minors.len(), count);
    let names: [u32; 3] = kani::any();
    kani::assume(names[0] != names[1] && names[1] != names[2] && names[0] != names[2]);
    let expected = if count >= 2 && *major == names[0] {
        Some(&stack[length - 2])
    } else if count >= 2 && *major == names[1] {
        Some(&stack[length - 3])
    } else if count == 3 && *major == names[2] {
        Some(&stack[length - 4])
    } else {
        None
    };
    assert_eq!(branch(&names[..count], minors, major), expected);
    kani::cover!(count == 0 && expected.is_none());
    kani::cover!(count == 3 && length == 6 && *major == names[2]);
}
