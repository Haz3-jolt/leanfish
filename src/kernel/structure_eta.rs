use super::{CheckError, ExprId, Unsupported};
use crate::term::NameId;

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

#[derive(Clone)]
struct Constructor {
    family: NameId,
    name: NameId,
    levels: Vec<usize>,
    arguments: Vec<ExprId>,
}

#[derive(Clone)]
struct VerifiedInstance {
    family: NameId,
    constructors: Vec<NameId>,
    indices: usize,
    recursive: bool,
    levels: Vec<usize>,
    parameters: Vec<(ExprId, ExprId)>,
    domains: Vec<ExprId>,
}

struct ConversionGuard {
    remaining: usize,
    active: Vec<(ExprId, ExprId)>,
}

trait StructureConversion {
    fn guard(&mut self) -> &mut ConversionGuard;
    fn constructor(&mut self, term: ExprId) -> Result<Option<Constructor>, CheckError>;
    fn instance(&mut self, receiver: ExprId) -> Result<Option<VerifiedInstance>, CheckError>;
    fn field(
        &mut self,
        instance: &VerifiedInstance,
        receiver: ExprId,
        index: usize,
    ) -> Result<(ExprId, ExprId), CheckError>;
    fn convert(&mut self, ty: ExprId, left: ExprId, right: ExprId) -> Result<bool, CheckError>;
}

fn structure_eta(
    ctx: &mut impl StructureConversion,
    left: ExprId,
    right: ExprId,
) -> Result<bool, CheckError> {
    let guard = ctx.guard();
    if guard.remaining == 0
        || guard.active.contains(&(left, right))
        || guard.active.contains(&(right, left))
    {
        return Err(Unsupported("structure eta recursion"));
    }
    guard.remaining -= 1;
    guard.active.push((left, right));
    let result = compare(ctx, left, right);
    ctx.guard().active.pop();
    result
}

fn compare(
    ctx: &mut impl StructureConversion,
    left: ExprId,
    right: ExprId,
) -> Result<bool, CheckError> {
    let (constructor, receiver) = if let Some(spine) = ctx.constructor(left)? {
        (spine, right)
    } else if let Some(spine) = ctx.constructor(right)? {
        (spine, left)
    } else {
        return Ok(false);
    };
    let Some(instance) = ctx.instance(receiver)? else {
        return Ok(false);
    };
    if instance.indices != 0
        || instance.recursive
        || instance.family != constructor.family
        || instance.constructors.as_slice() != [constructor.name]
        || instance.levels.iter().ne(&constructor.levels)
    {
        return Ok(false);
    }
    let Some((parameters, fields)) = constructor
        .arguments
        .split_at_checked(instance.parameters.len())
    else {
        return Ok(false);
    };
    if fields.len() != instance.domains.len() {
        return Ok(false);
    }
    for (&argument, &(ty, parameter)) in parameters.iter().zip(&instance.parameters) {
        if !ctx.convert(ty, argument, parameter)? {
            return Ok(false);
        }
    }
    for (index, &argument) in fields.iter().enumerate() {
        let (ty, projection) = ctx.field(&instance, receiver, index)?;
        if !ctx.convert(ty, argument, projection)? {
            return Ok(false);
        }
    }
    Ok(true)
}
