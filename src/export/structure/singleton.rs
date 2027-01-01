use super::CheckedGroup;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::export::recursive::Family;
use crate::export::{Arena, Constructor, Decoder, Expr, InductiveType, LevelId, Recursor};
use crate::level::Scope;
use std::io::BufRead;

#[derive(Clone, Copy, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum Sort {
    Prop,
    PossiblyProp,
    Positive,
}

fn permits(
    sort: Sort,
    impredicative: bool,
    projections: bool,
    eta: bool,
    is_k: bool,
    rec_k: bool,
    large: bool,
) -> bool {
    if eta && !projections || is_k != rec_k || is_k && sort != Sort::Prop {
        return false;
    }
    if impredicative {
        return sort == Sort::Prop && !projections && !large;
    }
    !large || sort == Sort::Positive || is_k || eta
}

pub(super) fn check(
    owner: &InductiveType,
    ctor: &Constructor,
    rec: &Recursor,
    decoder: &Decoder<impl BufRead>,
    arena: &Arena,
) -> Result<CheckedGroup, CheckError> {
    if owner.is_unsafe || owner.is_rec || ctor.is_unsafe || rec.is_unsafe {
        return Err(Unsupported("unsafe or recursive singleton"));
    }
    let family = owner.decl.signature(decoder, arena)?;
    let constructor = ctor.decl.signature(decoder, arena)?;
    let recursor = rec.decl.signature(decoder, arena)?;
    let level = match *arena.get(family.ty) {
        Expr::Sort(level) => level,
        ref expr if crate::export::inductive::needs_reduction(expr) => {
            return Err(Unsupported("singleton sort requires reduction"));
        }
        _ => return Err(Invalid("singleton family must be a sort")),
    };
    let mut scope = Scope::new(&arena.levels, &family.params)?;
    let zeroes = vec![LevelId::ZERO; family.params.len()];
    let sort = if scope.sort(level)? == 0 {
        Sort::Prop
    } else if scope.with_arguments(&family.params, &zeroes, |at_zero| at_zero.sort(level))? == 0 {
        Sort::PossiblyProp
    } else {
        Sort::Positive
    };
    if !permits(
        sort,
        owner.is_impredicative,
        owner.has_projections,
        owner.has_eta,
        owner.is_k,
        rec.k,
        owner.has_large_elim,
    ) {
        return Err(Invalid("singleton elimination mode"));
    }
    let mut schema = Family::new(&family, recursor.name, Vec::new());
    schema.add_constructor(arena, constructor.name, constructor.ty)?;
    schema.check_eliminator(decoder, arena, rec, &recursor, owner.has_large_elim)?;
    Ok(CheckedGroup::new(family, [constructor], recursor))
}

#[cfg(kani)]
#[kani::proof]
fn singleton_elimination() {
    let sort = kani::any();
    let [imp, projections, eta, owner, rec, large] = kani::any::<[bool; 6]>();
    let allowed = permits(sort, imp, projections, eta, owner, rec, large);
    let k_like = sort == Sort::Prop && owner && rec;
    let ordinary = !owner && !rec && (!large || sort == Sort::Positive || eta);
    let restricted = imp && (large || projections || sort != Sort::Prop);
    assert_eq!(
        allowed,
        !restricted && (!eta || projections) && (k_like || ordinary)
    );
    kani::cover!(allowed && rec && large && !eta);
    kani::cover!(allowed && imp && !large);
    kani::cover!(allowed && large && sort == Sort::PossiblyProp);
    kani::cover!(!allowed && owner && rec && sort == Sort::PossiblyProp);
}
