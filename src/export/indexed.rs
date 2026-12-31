use super::structure::CheckedGroup;
use super::{Arena, Component, Constructor, Decoder, InductiveType, NameId, Object, Recursor};
use crate::CheckError::{self, Unsupported};
use crate::indexed::{Candidate, Flags};
use crate::term;
use std::io::BufRead;

impl InductiveType {
    pub(super) fn check_indexed(
        &self,
        ctor: &Constructor,
        rec: &Recursor,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<CheckedGroup, CheckError> {
        let flags = Flags {
            large: self.has_large_elim,
            is_k: self.is_k,
            rec_k: rec.k,
            impredicative: self.is_impredicative,
            eta: self.has_eta,
            projections: self.has_projections,
            recursive: self.is_rec,
            unsafe_decl: self.is_unsafe || ctor.is_unsafe || rec.is_unsafe,
        };
        if flags.recursive || flags.unsafe_decl {
            return Err(Unsupported("inductive semantics"));
        }
        let family = self.decl.signature(decoder, arena)?;
        let constructor = ctor.decl.signature(decoder, arena)?;
        let mut recursor = rec.decl.signature(decoder, arena)?;
        let candidate = Candidate {
            family: (&family).into(),
            ctor: (&constructor).into(),
            rec: (&recursor).into(),
            target_names: ["u", "u_1"].map(|name| {
                decoder
                    .canonical
                    .get(&(NameId(0), Component::Str(name.into())))
                    .map(|id| id.0)
            }),
            params: self.num_params,
            indices: self.num_indices,
            fields: ctor.num_fields,
            rhs: rec.rules.first().map(|Object(rule)| rule.rhs),
            flags,
        };
        recursor.recursor = Some(term::Recursor::Indexed(candidate.check(arena)?));
        Ok(CheckedGroup::new(family, [constructor], recursor))
    }
}
