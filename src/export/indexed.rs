use super::{Arena, DeclRefs, Decoder, Inductive, Object};
use crate::CheckError::{self, Unsupported};
use crate::indexed::{Candidate, Flags};
use crate::term::Signature;
use std::io::BufRead;

impl Inductive {
    pub(super) fn check_indexed(
        &self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
    ) -> Result<[Signature; 3], CheckError> {
        let ([Object(owner)], [Object(ctor)], [Object(rec)]) =
            (&*self.types, &*self.ctors, &*self.recs)
        else {
            return Err(Unsupported("inductive semantics"));
        };
        let flags = Flags {
            large: owner.has_large_elim,
            is_k: owner.is_k,
            rec_k: rec.k,
            impredicative: owner.is_impredicative,
            eta: owner.has_eta,
            projections: owner.has_projections,
            recursive: owner.is_rec,
            unsafe_decl: owner.is_unsafe || ctor.is_unsafe || rec.is_unsafe,
        };
        if owner.num_params != 2 || owner.num_indices != 1 || flags.recursive || flags.unsafe_decl {
            return Err(Unsupported("inductive semantics"));
        }
        let signature = |decl: &DeclRefs| -> Result<_, CheckError> {
            Ok(Signature {
                name: decoder.name(decl.name)?,
                params: decl
                    .level_params
                    .iter()
                    .map(|&id| decoder.name(id))
                    .collect::<Result<_, _>>()?,
                ty: arena.resolve(decl.r#type)?,
                recursor: None,
            })
        };
        let family = signature(&owner.decl)?;
        let constructor = signature(&ctor.decl)?;
        let mut recursor = signature(&rec.decl)?;
        let candidate = Candidate {
            family: (&family).into(),
            ctor: (&constructor).into(),
            rec: (&recursor).into(),
            params: owner.num_params,
            indices: owner.num_indices,
            fields: ctor.num_fields,
            rhs: rec.rules.first().map(|Object(rule)| rule.rhs),
            flags,
        };
        recursor.recursor = Some(candidate.check(arena)?);
        Ok([family, constructor, recursor])
    }
}
