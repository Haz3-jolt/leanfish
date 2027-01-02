use super::{Arena, Decoder, Expr, ExprId, Level, LevelId, NameId, Signature};
use crate::CheckError::{self, Unsupported};
use crate::Declarations;
use std::collections::BTreeMap;
use std::io::BufRead;

mod encoder;
#[cfg(kani)]
mod proofs;

const UNCHECKED: CheckError = Unsupported("unchecked string prelude");

pub(crate) struct CheckedStrings {
    string: NameId,
    bytes: NameId,
    ids: BTreeMap<Vec<u8>, u32>,
}

#[cfg_attr(kani, derive(kani::Arbitrary))]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum Literal {
    Text(u32),
    Utf8(u32),
}

impl Literal {
    pub fn family(self, checked: Option<&CheckedStrings>) -> Result<NameId, CheckError> {
        let checked = checked.ok_or(UNCHECKED)?;
        Ok(match self {
            Self::Text(_) => checked.string,
            Self::Utf8(_) => checked.bytes,
        })
    }

    pub fn project(
        self,
        checked: Option<&CheckedStrings>,
        owner: NameId,
        index: usize,
    ) -> Result<Self, CheckError> {
        match self {
            Self::Text(id) if index == 0 && owner == self.family(checked)? => Ok(Self::Utf8(id)),
            _ => Err(Unsupported("string or byte array projection")),
        }
    }
}

pub(super) fn decode(
    checked: Option<&mut CheckedStrings>,
    text: String,
    intern: impl FnOnce(&mut BTreeMap<Vec<u8>, u32>, Vec<u8>) -> u32,
) -> Result<Expr, CheckError> {
    let ids = &mut checked.ok_or(UNCHECKED)?.ids;
    Ok(Expr::Text(intern(ids, text.into_bytes())))
}

#[derive(Clone, Copy)]
enum Universe {
    Zero,
    One,
    Param,
    SuccParam,
}

enum Shape<'a> {
    Sort(Universe),
    Var(usize),
    Apply(&'static str, &'a [Universe], &'a [Shape<'a>]),
    Pi(&'a Shape<'a>, &'a Shape<'a>),
    Lam(&'a Shape<'a>, &'a Shape<'a>),
    Let(&'a Shape<'a>, &'a Shape<'a>, &'a Shape<'a>),
    Nat(u32),
}

struct Schema<'a, Resolve, Lookup> {
    resolve: Resolve,
    arena: &'a Arena,
    lookup: Lookup,
}

use Shape::*;
use Universe::*;

const fn constant(name: &'static str) -> Shape<'static> {
    Apply(name, &[], &[])
}

impl<'a, Resolve, Lookup> Schema<'a, Resolve, Lookup>
where
    Resolve: Fn(NameId, &str) -> Option<NameId>,
    Lookup: Fn(NameId) -> Option<&'a Signature>,
{
    fn level(&self, id: LevelId, expected: Universe, decl: &Signature) -> bool {
        let param = |level| matches!(self.arena.levels.get(level), Some(Level::Param(name)) if decl.params == [name]);
        match (expected, self.arena.levels.get(id)) {
            (Zero, _) => id == LevelId::ZERO,
            (One, Some(Level::Succ(LevelId::ZERO))) => true,
            (Param, _) => param(id),
            (SuccParam, Some(Level::Succ(level))) => param(level),
            _ => false,
        }
    }

    fn matches(&self, mut id: ExprId, shape: &Shape, decl: &Signature) -> bool {
        match (shape, self.arena.get(id)) {
            (Sort(expected), Expr::Sort(level)) => self.level(*level, *expected, decl),
            (Var(index), Expr::BVar(actual)) => actual == index,
            (Nat(expected), Expr::Nat(value)) => {
                value.value == crate::natural::Magnitude::Small(*expected)
            }
            (Pi(first, rest), Expr::Pi { domain, body })
            | (Lam(first, rest), Expr::Lam { domain, body }) => {
                self.matches(*domain, first, decl) && self.matches(*body, rest, decl)
            }
            (Let(domain, binding, rest), Expr::Let { ty, value, body }) => {
                self.matches(*ty, domain, decl)
                    && self.matches(*value, binding, decl)
                    && self.matches(*body, rest, decl)
            }
            (Apply(path, universes, args), _) => {
                for arg in args.iter().rev() {
                    let Expr::App { function, argument } = *self.arena.get(id) else {
                        return false;
                    };
                    if !self.matches(argument, arg, decl) {
                        return false;
                    }
                    id = function;
                }
                matches!(self.arena.get(id), Expr::Const { name, levels }
                    if Some(*name) == (self.resolve)(NameId(0), path) && levels.len() == universes.len()
                    && levels.iter().zip(*universes).all(|(&level, &expected)| self.level(level, expected, decl)))
            }
            _ => false,
        }
    }

    fn family(
        &self,
        path: &str,
        [universes, params, indices]: [usize; 3],
        structure: bool,
        ty: Shape,
        constructors: &[(&str, usize, Shape)],
    ) -> Option<NameId> {
        let name = (self.resolve)(NameId(0), path)?;
        let decl = (self.lookup)(name)?;
        let info = decl.inductive.as_ref()?;
        if decl.params.len() != universes
            || !self.matches(decl.ty, &ty, decl)
            || info.family != name
            || info.num_params != params
            || info.num_indices != indices
            || info.has_eta != structure
            || info.has_projections != structure
            || info.k != (indices != 0)
            || info.num_motives != 1
            || info.num_minors != constructors.len()
            || info.constructors.len() != constructors.len()
        {
            return None;
        }
        for (ctor, (part, fields, signature)) in info.constructors.iter().zip(constructors) {
            let member = (self.lookup)(ctor.name)?;
            if ctor.name != (self.resolve)(name, part)?
                || ctor.num_fields != *fields
                || member.params.len() != universes
                || !self.matches(member.ty, signature, member)
            {
                return None;
            }
        }
        Some(name)
    }

    fn definition(&self, path: &str, ty: Shape, body: Shape) -> Option<()> {
        let decl = (self.lookup)((self.resolve)(NameId(0), path)?)?;
        let value = decl.body?;
        (decl.params.is_empty()
            && self.matches(decl.ty, &ty, decl)
            && self.matches(value, &body, decl))
        .then_some(())
    }

    fn encoder(&self) -> Option<()> {
        self.definition(
            "String.utf8EncodeChar",
            Pi(&constant("Char"), &encoder::BYTE_LIST),
            encoder::BODY,
        )
    }

    fn string(&self) -> Option<NameId> {
        let valid = Apply("ByteArray.IsValidUTF8", &[], &[Var(0)]);
        let ctor = Pi(&constant("ByteArray"), &Pi(&valid, &constant("String")));
        self.family(
            "String",
            [0; 3],
            true,
            Sort(One),
            &[("ofByteArray", 2, ctor)],
        )
    }
}

pub(super) fn authenticate(
    decoder: &Decoder<impl BufRead>,
    arena: &Arena,
    declarations: &Declarations,
) -> Option<CheckedStrings> {
    arena.nat.as_ref()?;
    let resolve = |parent, path: &str| {
        path.split('.')
            .try_fold(parent, |owner, part| decoder.child(owner, part))
    };
    let schema = Schema {
        resolve,
        arena,
        lookup: |name| declarations.get(&name),
    };
    let universe = Sort(SuccParam);
    let bytes = constant("ByteArray");
    let chars = Apply("List", &[Zero], &[constant("Char")]);
    schema.family(
        "List",
        [1, 1, 0],
        false,
        Pi(&universe, &universe),
        &[
            ("nil", 0, Pi(&universe, &Apply("List", &[Param], &[Var(0)]))),
            (
                "cons",
                2,
                Pi(
                    &universe,
                    &Pi(
                        &Var(0),
                        &Pi(
                            &Apply("List", &[Param], &[Var(1)]),
                            &Apply("List", &[Param], &[Var(2)]),
                        ),
                    ),
                ),
            ),
        ],
    )?;
    schema.family(
        "Array",
        [1, 1, 0],
        true,
        Pi(&universe, &universe),
        &[(
            "mk",
            1,
            Pi(
                &universe,
                &Pi(
                    &Apply("List", &[Param], &[Var(0)]),
                    &Apply("Array", &[Param], &[Var(1)]),
                ),
            ),
        )],
    )?;
    for (path, width) in [("UInt8", 8), ("UInt32", 32)] {
        let bits = Apply(
            "OfNat.ofNat",
            &[Zero],
            &[
                constant("Nat"),
                Nat(width),
                Apply("instOfNatNat", &[], &[Nat(width)]),
            ],
        );
        schema.family(
            path,
            [0; 3],
            true,
            Sort(One),
            &[(
                "ofBitVec",
                1,
                Pi(&Apply("BitVec", &[], &[bits]), &constant(path)),
            )],
        )?;
    }
    schema.family(
        "Char",
        [0; 3],
        true,
        Sort(One),
        &[(
            "mk",
            2,
            Pi(
                &constant("UInt32"),
                &Pi(
                    &Apply("UInt32.IsValidChar", &[], &[Var(0)]),
                    &constant("Char"),
                ),
            ),
        )],
    )?;
    let array = schema.family(
        "ByteArray",
        [0; 3],
        true,
        Sort(One),
        &[(
            "mk",
            1,
            Pi(&Apply("Array", &[Zero], &[constant("UInt8")]), &bytes),
        )],
    )?;
    schema.family(
        "Eq",
        [1, 2, 1],
        false,
        Pi(&Sort(Param), &Pi(&Var(0), &Pi(&Var(1), &Sort(Zero)))),
        &[(
            "refl",
            0,
            Pi(
                &Sort(Param),
                &Pi(&Var(0), &Apply("Eq", &[Param], &[Var(1), Var(0), Var(0)])),
            ),
        )],
    )?;
    schema.encoder()?;
    let encoded = Apply(
        "List.flatMap",
        &[Zero, Zero],
        &[
            constant("Char"),
            constant("UInt8"),
            constant("String.utf8EncodeChar"),
            Var(0),
        ],
    );
    schema.definition(
        "List.utf8Encode",
        Pi(&chars, &bytes),
        Lam(
            &chars,
            &Apply(
                "ByteArray.mk",
                &[],
                &[Apply("Array.mk", &[Zero], &[constant("UInt8"), encoded])],
            ),
        ),
    )?;
    let equation = Apply(
        "Eq",
        &[One],
        &[
            constant("ByteArray"),
            Var(1),
            Apply("List.utf8Encode", &[], &[Var(0)]),
        ],
    );
    schema.family(
        "ByteArray.IsValidUTF8",
        [0, 1, 0],
        false,
        Pi(&bytes, &Sort(Zero)),
        &[(
            "intro",
            2,
            Pi(
                &bytes,
                &Pi(
                    &chars,
                    &Pi(&equation, &Apply("ByteArray.IsValidUTF8", &[], &[Var(2)])),
                ),
            ),
        )],
    )?;
    let string = schema.string()?;
    Some(CheckedStrings {
        string,
        bytes: array,
        ids: BTreeMap::new(),
    })
}
