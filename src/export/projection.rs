use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::BinderType;
use crate::level::LevelId;
use crate::term::{Arena, Expr, ExprId, NameId};

#[cfg(test)]
mod tests;

struct DataStructure<'a> {
    name: NameId,
    constructor: NameId,
    levels: &'a [LevelId],
    parameter_sorts: &'a [usize],
    fields: &'a [ExprId],
}

#[derive(Clone, Copy)]
struct Application<'a> {
    head: NameId,
    levels: &'a [LevelId],
    args: &'a [ExprId],
}

#[derive(Clone, Copy)]
struct Receiver<'a> {
    ty: Application<'a>,
    constructor: Option<Application<'a>>,
}

fn substitute(parameters: &[usize], earlier: usize, depth: usize, index: usize) -> Option<usize> {
    let offset = index.checked_sub(depth)?.checked_sub(earlier)?;
    let position = parameters.len().checked_sub(offset.checked_add(1)?)?;
    parameters[position].checked_add(depth)
}

fn field_type(
    arena: &Arena,
    mut field: ExprId,
    earlier: usize,
    parameters: &[usize],
) -> Result<Vec<BinderType>, CheckError> {
    let mut ty = Vec::new();
    loop {
        let (component, rest) = match *arena.get(field) {
            Expr::Pi { domain, body } => (domain, Some(body)),
            _ => (field, None),
        };
        let Expr::BVar(index) = *arena.get(component) else {
            return Err(Unsupported("non-variable projection component"));
        };
        let lifted = substitute(parameters, earlier, ty.len(), index).ok_or(Unsupported(
            "dependent or out-of-scope projection component",
        ))?;
        ty.insert(0, BinderType::Var(lifted));
        let Some(body) = rest else {
            return Ok(ty);
        };
        field = body;
    }
}

fn project<'a>(
    arena: &Arena,
    descriptor: Option<&DataStructure>,
    projection: (NameId, usize, ExprId),
    infer_receiver: impl FnOnce(ExprId) -> Result<Receiver<'a>, CheckError>,
    mut infer: impl FnMut(ExprId) -> Result<Vec<BinderType>, CheckError>,
) -> Result<(Vec<BinderType>, Option<ExprId>), CheckError> {
    let data = descriptor.ok_or(Unsupported("no verified projection descriptor"))?;
    let (owner, index, expr) = projection;
    let Receiver { ty, constructor } = infer_receiver(expr)?;
    crate::term::projection_field(
        owner,
        data.name,
        ty.head,
        data.parameter_sorts.len(),
        ty.args.len(),
        data.fields.len(),
        index,
    )?;
    if ty.levels != data.levels {
        return Err(Unsupported("projection instance mismatch"));
    }
    let field = data.fields[index];
    let mut parameters = Vec::with_capacity(ty.args.len());
    for position in 0..data.parameter_sorts.len() {
        let arg = ty.args[position];
        let sort = data.parameter_sorts[position];
        let Expr::BVar(variable) = *arena.get(arg) else {
            return Err(Unsupported("non-variable projection parameter"));
        };
        if infer(arg)? != [BinderType::Sort(sort)] {
            return Err(Invalid("projection parameter sort mismatch"));
        }
        parameters.push(variable);
    }
    let result = field_type(arena, field, index, &parameters)?;
    let Some(ctor) = constructor else {
        return Ok((result, None));
    };
    if ctor.head != data.constructor || ctor.levels != ty.levels {
        return Err(Unsupported("not the projection constructor"));
    }
    let values = ctor
        .args
        .strip_prefix(ty.args)
        .filter(|values| values.len() == data.fields.len())
        .ok_or(Unsupported("projection constructor arguments"))?;
    for position in 0..data.fields.len() {
        let domain = data.fields[position];
        if infer(values[position])? != field_type(arena, domain, position, &parameters)? {
            return Err(Unsupported("projection constructor field type mismatch"));
        }
    }
    Ok((result, Some(values[index])))
}

#[cfg(kani)]
#[kani::proof]
fn parameter_selection_and_lift() {
    let parameters: [usize; 3] = kani::any();
    let count: usize = kani::any();
    kani::assume(count <= parameters.len());
    let depth: usize = kani::any();
    let earlier: usize = kani::any();
    let index: usize = kani::any();
    let result = substitute(&parameters[..count], earlier, depth, index);
    let start = earlier as u128 + depth as u128;
    let end = start + count as u128;
    if (index as u128) < start || index as u128 >= end {
        kani::cover!(index == 0 && earlier == 1 && depth == 0);
        kani::cover!(index == usize::MAX && depth == 0 && earlier == 0);
        assert_eq!(result, None);
    } else {
        let position = (end - 1 - index as u128) as usize;
        let lifted = parameters[position] as u128 + depth as u128;
        kani::cover!(count == 3 && position == 2 && depth == 2 && lifted == 5);
        kani::cover!(lifted > usize::MAX as u128);
        assert_eq!(result, usize::try_from(lifted).ok());
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn two_field_projection() {
    use BinderType::{Sort, Var};
    let mut arena = Arena::default();
    let first = arena.push(0, Expr::BVar(1)).unwrap();
    let beta = arena.push(1, Expr::BVar(2)).unwrap();
    let alpha = arena.push(2, Expr::BVar(3)).unwrap();
    let second = crate::term::model_expr_id(3);
    let data = DataStructure {
        name: NameId(1),
        constructor: NameId(2),
        levels: &[],
        parameter_sorts: &[1, 2],
        fields: &[first, first],
    };
    let owner = NameId(kani::any());
    let head = NameId(kani::any());
    let ctor = NameId(kani::any());
    let index: usize = kani::any();
    let arity: usize = kani::any();
    kani::assume(arity <= 5);
    let args = [alpha, beta, first, second, first];
    let receiver = Receiver {
        ty: Application {
            head,
            levels: &[],
            args: &args[..2],
        },
        constructor: Some(Application {
            head: ctor,
            levels: &[],
            args: &args[..arity],
        }),
    };
    let verified: bool = kani::any();
    let result = project(
        &arena,
        verified.then_some(&data),
        (owner, index, first),
        |_| Ok(receiver),
        |arg| {
            Ok(vec![if arg == alpha {
                Sort(1)
            } else if arg == beta {
                Sort(2)
            } else if arg == first {
                Var(3)
            } else {
                Var(2)
            }])
        },
    );
    let valid = verified
        && owner == data.name
        && head == data.name
        && ctor == data.constructor
        && arity == 4
        && index < 2;
    assert_eq!(result.is_ok(), valid);
    if let Ok((ty, value)) = result {
        kani::cover!(index == 0);
        kani::cover!(index == 1);
        assert_eq!(ty, [Var(3 - index)]);
        assert_eq!(value, Some(args[2 + index]));
    }
}
