use super::*;
use crate::level::{LevelId, Scope};
use rules::Domain;

mod rules;
mod tests;

pub(super) fn check<'group, R: BufRead>(
    group: &'group Inductive,
    decoder: &Decoder<R>,
    arena: &Arena,
    declarations: &HashSet<NameId>,
    parameter: impl Fn(LevelId) -> Option<NameId>,
) -> Result<Vec<&'group DeclRefs>, CheckError> {
    group.check_structure(decoder, arena)?;
    let ([Object(ty)], [Object(rec)]) = (&group.types[..], &group.recs[..]) else {
        return Err(Unsupported("mutual enumeration"));
    };
    if ty.num_params != 0
        || ty.num_indices != 0
        || !ty.decl.level_params.is_empty()
        || ty.ctors.len() == 1
        || group.ctors.iter().any(|Object(ctor)| ctor.num_fields != 0)
    {
        return Err(Unsupported("not a closed empty type or enumeration"));
    }
    if [
        ty.is_unsafe,
        ty.is_rec,
        ty.is_k,
        ty.has_eta,
        ty.has_projections,
        ty.is_impredicative,
        rec.is_unsafe,
        rec.k,
    ]
    .iter()
    .any(|&flag| flag != Some(false))
        || group
            .ctors
            .iter()
            .any(|Object(ctor)| ctor.is_unsafe != Some(false))
    {
        return Err(Unsupported("enumeration flags"));
    }
    let Expr::Sort(level) = arena.get(arena.resolve(ty.decl.r#type)?) else {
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
    let owner = decoder.name(ty.decl.name)?;
    let constant = |id| match arena.get(id) {
        Expr::Const { name, levels } if levels.is_empty() => Some(*name),
        _ => None,
    };
    for Object(ctor) in &group.ctors {
        let result = arena.resolve(ctor.decl.r#type)?;
        if matches!(arena.get(result), Expr::App { .. }) {
            return Err(Unsupported("constructor result requires reduction"));
        }
        if constant(result) != Some(owner) {
            return Err(Invalid("incorrect enumeration constructor result"));
        }
    }
    let constructors = ty
        .ctors
        .iter()
        .map(|&id| decoder.name(id).map(|name| name.0))
        .collect::<Result<Vec<_>, _>>()?;
    let universe = rec
        .decl
        .level_params
        .first()
        .map(|&id| decoder.name(id))
        .transpose()?;
    let domain = |id| match *arena.get(id) {
        Expr::Pi { domain, body } if constant(domain) == Some(owner) => {
            let Expr::Sort(level) = arena.get(body) else {
                return None;
            };
            match universe {
                Some(name) if parameter(*level) == Some(name) => Some(Domain::Motive),
                None if *level == LevelId::ZERO => Some(Domain::Motive),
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
    let major = rules::prefix(arena.resolve(rec.decl.r#type)?, &constructors, |id| {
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
    let mut members = vec![&ty.decl; count + 1];
    for Object(ctor) in &group.ctors {
        members[1 + ctor.cidx as usize] = &ctor.decl;
    }
    members.push(&rec.decl);
    for member in &members {
        if declarations.contains(&decoder.name(member.name)?) {
            return Err(Invalid("duplicate declaration name"));
        }
    }
    Ok(members)
}
