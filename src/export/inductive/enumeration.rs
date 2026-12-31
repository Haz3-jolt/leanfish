use super::*;
use crate::export::structure::CheckedGroup;
use crate::level::{Level, LevelId, Scope};
use crate::term::{EnumerationRecursor, Recursor};
use rules::Domain;

mod rules;
#[cfg(test)]
mod tests;

pub(in crate::export) fn check<R: BufRead>(
    group: &Inductive,
    decoder: &Decoder<R>,
    arena: &Arena,
) -> Result<CheckedGroup, CheckError> {
    let ([Object(ty)], [Object(rec)]) = (&group.types[..], &group.recs[..]) else {
        return Err(Unsupported("mutual enumeration"));
    };
    if ty.num_params != 0 || ty.num_indices != 0 || !ty.decl.level_params.is_empty() {
        return Err(Unsupported("not a closed empty type or enumeration"));
    }
    if ty.is_unsafe
        || ty.is_rec
        || ty.is_k
        || ty.has_eta
        || ty.has_projections
        || ty.is_impredicative
        || rec.is_unsafe
        || rec.k
        || group.ctors.iter().any(|Object(ctor)| ctor.is_unsafe)
    {
        return Err(Unsupported("enumeration flags"));
    }
    let family = decoder.signature(arena, &ty.decl)?;
    let mut recursor = decoder.signature(arena, &rec.decl)?;
    let Expr::Sort(level) = arena.get(family.ty) else {
        return Err(Unsupported("enumeration sort requires reduction"));
    };
    let prop = Scope::new(&arena.levels, &[])?.sort(*level)? == 0;
    let count = ty.ctors.len();
    if !rules::elimination(
        prop,
        count,
        ty.has_large_elim,
        rec.decl.level_params.len(),
        rec.rules.len(),
    ) {
        return Err(Invalid("incorrect enumeration elimination"));
    }
    let owner = family.name;
    let constant = |id| match arena.get(id) {
        Expr::Const { name, levels } if levels.is_empty() => Some(*name),
        _ => None,
    };
    let mut ordered = group.ctors.iter().collect::<Vec<_>>();
    ordered.sort_unstable_by_key(|Object(ctor)| ctor.cidx);
    let mut signatures = Vec::with_capacity(count);
    for Object(ctor) in ordered {
        let signature = decoder.signature(arena, &ctor.decl)?;
        if matches!(arena.get(signature.ty), Expr::App { .. }) {
            return Err(Unsupported("constructor result requires reduction"));
        }
        if constant(signature.ty) != Some(owner) {
            return Err(Invalid("incorrect enumeration constructor result"));
        }
        signatures.push(signature);
    }
    let constructors: Vec<_> = signatures.iter().map(|ctor| ctor.name.0).collect();
    let universe = recursor.params.first().copied();
    // These families declare no universe parameters, so Lean always generates
    // the root name u when elimination introduces a motive universe.
    if let Some(name) = universe
        && decoder
            .canonical
            .get(&(NameId(0), Component::Str("u".into())))
            != Some(&name)
    {
        return Err(Invalid("incorrect enumeration recursor universe"));
    }
    let domain = |id| match *arena.get(id) {
        Expr::Pi { domain, body } if constant(domain) == Some(owner) => {
            let Expr::Sort(level) = arena.get(body) else {
                return None;
            };
            match (universe, arena.levels.get(*level)) {
                (Some(name), Some(Level::Param(actual))) if actual == name => Some(Domain::Motive),
                (None, _) if *level == LevelId::ZERO => Some(Domain::Motive),
                _ => None,
            }
        }
        Expr::App { function, argument } => {
            let Expr::BVar(index) = *arena.get(function) else {
                return None;
            };
            Some(Domain::Minor(index, constant(argument)?.0))
        }
        _ => None,
    };
    let major = rules::prefix(recursor.ty, &constructors, |id| {
        let Expr::Pi { domain: ty, body } = *arena.get(id) else {
            return None;
        };
        Some((domain(ty)?, body))
    })
    .ok_or(Invalid("incorrect enumeration motive or minor"))?;
    let bad_major = Invalid("incorrect enumeration major or result");
    let Expr::Pi {
        domain: input,
        body,
    } = *arena.get(major)
    else {
        return Err(bad_major);
    };
    let Expr::App { function, argument } = *arena.get(body) else {
        return Err(bad_major);
    };
    if constant(input) != Some(owner)
        || *arena.get(function) != Expr::BVar(count + 1)
        || *arena.get(argument) != Expr::BVar(0)
    {
        return Err(bad_major);
    }
    if count.saturating_mul(rec.rules.len()) > 1_000_000 {
        return Err(Unsupported("enumeration rule work limit"));
    }
    for Object(rule) in &rec.rules {
        let name = decoder.name(rule.ctor)?;
        let tag = constructors
            .iter()
            .position(|&ctor| ctor == name.0)
            .ok_or(Invalid("foreign enumeration rule"))?;
        let result = rules::prefix(arena.resolve(rule.rhs)?, &constructors, |id| {
            let Expr::Lam { domain: ty, body } = *arena.get(id) else {
                return None;
            };
            Some((domain(ty)?, body))
        })
        .ok_or(Invalid("incorrect enumeration rule telescope"))?;
        if !matches!(*arena.get(result), Expr::BVar(index) if rules::selects(count, tag, index)) {
            return Err(Invalid("incorrect enumeration branch"));
        }
    }
    recursor.recursor = Some(Recursor::Enumeration(EnumerationRecursor {
        family: owner,
        constructors: signatures.iter().map(|ctor| ctor.name).collect(),
    }));
    Ok(CheckedGroup::new(family, signatures, recursor))
}
