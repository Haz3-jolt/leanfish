use super::{Arena, Decoder, Expr, InductiveType, NameId, Recursor};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::level::Scope;
use std::io::BufRead;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::export) enum MotiveScope {
    PropOnly,
    FreshSort,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::export) enum Sort {
    Prop,
    Param(NameId),
    Positive,
}

#[derive(Clone, Copy)]
pub(in crate::export) struct Binder {
    pub sort: Option<Sort>,
    pub recursive: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::export) enum Argument {
    Bound(usize),
    Compound,
}

pub(in crate::export) struct Constructor<'a> {
    pub telescope: &'a [Binder],
    pub result: &'a [Option<Argument>],
}

pub(in crate::export) struct CheckedFamily<'a> {
    pub sort: Option<Sort>,
    pub levels: &'a [NameId],
    pub parameters: usize,
    pub indices: usize,
    pub constructors: Option<&'a [Constructor<'a>]>,
}

struct CheckedRecursorView<'a> {
    levels: &'a [NameId],
    codomain: Option<Sort>,
    has_large_elim: bool,
}

impl CheckedFamily<'_> {
    fn resolve_sort(&self, sort: Option<Sort>) -> Result<Sort, CheckError> {
        let sort = sort.ok_or(Unsupported("unresolved elimination universe"))?;
        if let Sort::Param(name) = sort
            && !self.levels.contains(&name)
        {
            return Err(Invalid("unbound elimination universe"));
        }
        Ok(sort)
    }
}

pub(in crate::export) fn eligibility(
    family: &CheckedFamily<'_>,
) -> Result<MotiveScope, CheckError> {
    let sort = family.resolve_sort(family.sort)?;
    let constructors = family
        .constructors
        .ok_or(Unsupported("unchecked inductive group"))?;
    let mut singleton = constructors.len() == 1;
    for constructor in constructors {
        let depth = constructor.telescope.len();
        if depth < family.parameters
            || constructor.result.len().checked_sub(family.parameters) != Some(family.indices)
        {
            return Err(Invalid("constructor result arity"));
        }
        for (slot, argument) in constructor.result.iter().enumerate() {
            let argument = argument.ok_or(Unsupported("unresolved constructor result"))?;
            if matches!(argument, Argument::Bound(index) if index >= depth) {
                return Err(Invalid("unbound constructor result variable"));
            }
            if slot < family.parameters && argument != Argument::Bound(depth - 1 - slot) {
                return Err(Invalid("nonuniform constructor parameter"));
            }
        }
        let mut eta = family.indices == 0;
        for (slot, binder) in constructor.telescope.iter().enumerate() {
            let domain = family.resolve_sort(binder.sort)?;
            if slot < family.parameters {
                continue;
            }
            if matches!(sort, Sort::Param(_)) && domain != Sort::Prop && domain != sort {
                return Err(Unsupported("field universe bound"));
            }
            eta &= !binder.recursive && (sort != Sort::Prop || domain == Sort::Prop);
        }
        let fieldless_k = sort == Sort::Prop && depth == family.parameters;
        singleton &= fieldless_k || eta;
    }
    Ok(
        if sort == Sort::Positive || constructors.is_empty() || singleton {
            MotiveScope::FreshSort
        } else {
            MotiveScope::PropOnly
        },
    )
}

fn check_motive(
    family: &CheckedFamily<'_>,
    recursor: &CheckedRecursorView<'_>,
) -> Result<(), CheckError> {
    let scope = eligibility(family)?;
    let codomain = recursor
        .codomain
        .ok_or(Unsupported("unresolved recursor motive"))?;
    if !recursor.has_large_elim {
        if recursor.levels == family.levels && codomain == Sort::Prop {
            return Ok(());
        }
    } else if let [fresh, inherited @ ..] = recursor.levels
        && scope == MotiveScope::FreshSort
        && *fresh != NameId(0)
        && !family.levels.contains(fresh)
        && inherited == family.levels
        && codomain == Sort::Param(*fresh)
    {
        return Ok(());
    }
    Err(Invalid("inconsistent recursor elimination universe"))
}

impl Recursor {
    pub(in crate::export) fn check_elimination<R: BufRead>(
        &self,
        decoder: &Decoder<R>,
        arena: &Arena,
        owner: &InductiveType,
        family: &CheckedFamily<'_>,
    ) -> Result<(), CheckError> {
        if owner.all.len() != 1 || owner.num_nested != 0 || self.num_motives != 1 {
            return Err(Unsupported("mutual or nested elimination"));
        }
        let resolve = |levels: &[u32]| {
            levels
                .iter()
                .map(|&id| decoder.name(id))
                .collect::<Result<Vec<_>, _>>()
        };
        if family.parameters != self.num_params as usize
            || family.indices != self.num_indices as usize
            || family.levels != resolve(&owner.decl.level_params)?
            || family
                .constructors
                .is_none_or(|ctors| ctors.len() != owner.ctors.len())
        {
            return Err(Unsupported("missing matching checked family"));
        }
        let product = |ty| match *arena.get(ty) {
            Expr::Pi { domain, body } => Ok((domain, body)),
            _ => Err(Unsupported("recursor telescope requires reduction")),
        };
        let mut ty = arena.resolve(self.decl.r#type)?;
        for _ in 0..family.parameters {
            ty = product(ty)?.1;
        }
        let mut motive = product(ty)?.0;
        for _ in 0..=family.indices {
            motive = product(motive)?.1;
        }
        let Expr::Sort(level) = *arena.get(motive) else {
            return Err(Unsupported("motive codomain requires reduction"));
        };
        let levels = resolve(&self.decl.level_params)?;
        let mut scope = Scope::new(&arena.levels, &levels)?;
        let actual = scope.sort(level)?;
        let codomain = if actual == 0 {
            Sort::Prop
        } else if let Some(&name) = levels.first()
            && actual == scope.parameter_sort(name)?
        {
            Sort::Param(name)
        } else {
            return Err(Invalid("expected Prop or fresh motive sort"));
        };
        check_motive(
            family,
            &CheckedRecursorView {
                levels: &levels,
                codomain: Some(codomain),
                has_large_elim: owner.has_large_elim,
            },
        )
    }
}

#[cfg(kani)]
mod proof;
#[cfg(test)]
mod tests;
