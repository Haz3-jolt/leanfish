use super::{
    Arena, Component, DeclRefs, Decoder, Expr, Inductive, InductiveType, NameId, Object, Recursor,
};
use crate::CheckError::{self, Invalid, Malformed, Unsupported};
use std::collections::{HashMap, HashSet};
use std::io::BufRead;

mod arity;
#[cfg_attr(not(any(test, kani)), allow(dead_code))]
pub(super) mod elim;
#[cfg(test)]
mod enumeration;
#[cfg(kani)]
mod equation;
mod formation;
mod schema;

pub(crate) fn motive_target(
    family: &[NameId],
    levels: &[NameId],
    large: bool,
    canonical: impl Fn(usize) -> Option<NameId>,
) -> Result<Option<NameId>, CheckError> {
    const MISMATCH: CheckError = Invalid("recursor universe");
    if !large {
        return (levels == family).then_some(None).ok_or(MISMATCH);
    }
    for suffix in 0..=family.len() {
        let target = canonical(suffix).ok_or(MISMATCH)?;
        if !family.contains(&target) {
            return (levels.split_first() == Some((&target, family)))
                .then_some(Some(target))
                .ok_or(MISMATCH);
        }
    }
    Err(MISMATCH)
}

impl<R: BufRead> Decoder<R> {
    pub(super) fn recursor_target(
        &self,
        family: &[NameId],
        levels: &[NameId],
        large: bool,
    ) -> Result<Option<NameId>, CheckError> {
        motive_target(family, levels, large, |suffix| {
            let name = if suffix == 0 {
                "u".into()
            } else {
                format!("u_{suffix}")
            };
            self.canonical
                .get(&(NameId(0), Component::Str(name)))
                .copied()
        })
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn motive_universes() {
    let family = kani::any::<[u32; 2]>().map(NameId);
    let levels = kani::any::<[u32; 3]>().map(NameId);
    let count: usize = kani::any();
    kani::assume(count <= 3);
    let large = kani::any();
    let present = kani::any::<[bool; 3]>();
    let result = motive_target(&family, &levels[..count], large, |index| {
        present[index].then_some(NameId(index as u32 + 1))
    });
    let small = !large && count == 2 && levels[0] == family[0] && levels[1] == family[1];
    let uses = |name| family[0] == NameId(name) || family[1] == NameId(name);
    let target = if !uses(1) {
        1
    } else if !uses(2) {
        2
    } else {
        3
    };
    let known = present[0] && (target < 2 || present[1]) && (target < 3 || present[2]);
    let lifted = large && count == 3 && known && levels == [NameId(target), family[0], family[1]];
    assert_eq!(result == Ok(None), small);
    assert_eq!(result == Ok(Some(NameId(target))), lifted);
    assert_eq!(result.is_ok(), small || lifted);
    kani::cover!(small);
    kani::cover!(lifted && target == 3);
    kani::cover!(large && count == 3 && !known && result.is_err());
}

fn check_arity(arena: &Arena, ty: u32, expected: u64) -> Result<(), CheckError> {
    let (actual, end) = arity::telescope(arena.resolve(ty)?, |id| match arena.get(id) {
        Expr::Pi { body, .. } => Some(*body),
        _ => None,
    });
    if actual == expected {
        Ok(())
    } else if actual < expected && needs_reduction(arena.get(end)) {
        Err(Unsupported("inductive arity requires reduction"))
    } else {
        Err(Invalid("inductive telescope arity mismatch"))
    }
}

pub(super) fn needs_reduction(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::App { .. } | Expr::Const { .. } | Expr::Let { .. } | Expr::Proj { .. }
    )
}

impl Recursor {
    fn check_rules<R: BufRead>(
        &self,
        decoder: &Decoder<R>,
        owner: &InductiveType,
        mut fields: HashMap<NameId, u32>,
    ) -> Result<(), CheckError> {
        if self.num_indices != owner.num_indices {
            return Err(Malformed("incorrect recursor index count"));
        }
        if self.rules.is_empty() && !owner.has_large_elim {
            return Ok(());
        }
        if self.rules.len() != fields.len() {
            return Err(Malformed("incorrect recursor rule count"));
        }
        for Object(rule) in &self.rules {
            if fields.remove(&decoder.name(rule.ctor)?) != Some(rule.nfields) {
                return Err(Malformed(
                    "incorrect recursor rule constructor or field count",
                ));
            }
        }
        Ok(())
    }
}

impl Inductive {
    pub(super) fn check_structure<R: BufRead>(
        &self,
        decoder: &Decoder<R>,
        arena: &Arena,
    ) -> Result<(), CheckError> {
        let resolve = |indices: &[u32]| {
            indices
                .iter()
                .map(|&index| decoder.name(index))
                .collect::<Result<Vec<_>, _>>()
        };
        let mut declared = HashSet::new();
        let mut declare = |decl: &DeclRefs| {
            let name = decoder.name(decl.name)?;
            if name == NameId(0) || !declared.insert(name) {
                return Err(Malformed("anonymous or duplicate inductive declaration"));
            }
            arena.resolve(decl.r#type)?;
            let levels = resolve(&decl.level_params)?;
            let mut seen = HashSet::new();
            for &level in &levels {
                if level == NameId(0) || !seen.insert(level) {
                    return Err(Invalid("anonymous or duplicate inductive level parameter"));
                }
            }
            Ok((name, levels))
        };
        let Some(Object(first)) = self.types.first() else {
            return Err(Malformed("empty inductive group"));
        };
        let members = self
            .types
            .iter()
            .map(|Object(ty)| decoder.name(ty.decl.name))
            .collect::<Result<Vec<_>, _>>()?;
        let levels = resolve(&first.decl.level_params)?;
        let params = first.num_params;
        for Object(ty) in &self.types {
            let (_, ty_levels) = declare(&ty.decl)?;
            if resolve(&ty.all)? != members || ty.num_params != params || ty_levels != levels {
                return Err(Malformed("inconsistent inductive group"));
            }
            for &ctor in &ty.ctors {
                decoder.name(ctor)?;
            }
        }

        let mut ctors = HashMap::new();
        for Object(ctor) in &self.ctors {
            let (name, ctor_levels) = declare(&ctor.decl)?;
            if ctor.num_params != params || ctor_levels != levels {
                return Err(Malformed("inconsistent constructor parameters"));
            }
            decoder.name(ctor.induct)?;
            ctors.insert(name, ctor);
        }
        let nested = self.types.iter().any(|Object(ty)| ty.num_nested != 0);
        let mut recs = HashMap::new();
        for Object(rec) in &self.recs {
            let (name, rec_levels) = declare(&rec.decl)?;
            if resolve(&rec.all)? != members {
                return Err(Malformed("inconsistent recursor group"));
            }
            for Object(rule) in &rec.rules {
                decoder.name(rule.ctor)?;
                arena.resolve(rule.rhs)?;
            }
            if nested {
                continue;
            }
            if (rec_levels != levels && rec_levels.get(1..) != Some(levels.as_slice()))
                || rec.num_params != params
                || rec.num_motives as usize != self.types.len()
                || rec.num_minors as usize != self.ctors.len()
            {
                return Err(Malformed("inconsistent recursor parameters"));
            }
            recs.insert(name, rec);
        }

        for (Object(ty), owner) in self.types.iter().zip(members) {
            check_arity(
                arena,
                ty.decl.r#type,
                u64::from(params) + u64::from(ty.num_indices),
            )?;
            let mut fields = HashMap::new();
            for (index, &id) in ty.ctors.iter().enumerate() {
                let name = decoder.name(id)?;
                let ctor = ctors
                    .remove(&name)
                    .ok_or(Malformed("missing or repeated constructor"))?;
                if decoder.name(ctor.induct)? != owner || ctor.cidx as usize != index {
                    return Err(Malformed("incorrect constructor owner or index"));
                }
                fields.insert(name, ctor.num_fields);
            }
            if nested {
                continue;
            }
            let rec = decoder
                .canonical
                .get(&(owner, Component::Str("rec".into())))
                .and_then(|name| recs.remove(name))
                .ok_or(Malformed("missing inductive recursor"))?;
            rec.check_rules(decoder, ty, fields)?;
        }
        if !ctors.is_empty() {
            return Err(Malformed("unlisted constructor"));
        }
        if nested {
            return Err(Unsupported("nested inductive recursors"));
        }
        if !recs.is_empty() {
            return Err(Malformed("unlisted recursor"));
        }
        for Object(ctor) in &self.ctors {
            check_arity(
                arena,
                ctor.decl.r#type,
                u64::from(params) + u64::from(ctor.num_fields),
            )?;
        }
        for Object(rec) in &self.recs {
            let major = u64::from(params)
                + u64::from(rec.num_indices)
                + u64::from(rec.num_motives)
                + u64::from(rec.num_minors);
            check_arity(arena, rec.decl.r#type, major + 1)?;
        }
        Ok(())
    }
}
