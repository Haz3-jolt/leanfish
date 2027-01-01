use super::NameId;
use crate::CheckError::{self, Unsupported};

mod prelude;
pub(crate) use prelude::Prelude;

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

#[derive(Debug, Eq, PartialEq)]
pub(super) enum Literal {
    Text(String),
    Bytes(Vec<u8>),
}

#[derive(Clone, Copy)]
pub(super) struct CheckedPrelude {
    string: NameId,
    byte_array: NameId,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct TypedLiteral {
    ty: NameId,
    bytes: Vec<u8>,
}

impl Literal {
    pub(super) fn from_hex(hex: &[u8]) -> Option<Self> {
        let (pairs, remainder) = hex.as_chunks::<2>();
        if !remainder.is_empty() {
            return None;
        }
        let digit = |byte| match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            _ => None,
        };
        let mut bytes = Vec::with_capacity(pairs.len());
        for &[high, low] in pairs {
            bytes.push(digit(high)? << 4 | digit(low)?);
        }
        Some(Self::Bytes(bytes))
    }

    pub(super) fn infer(
        self,
        prelude: Option<&CheckedPrelude>,
    ) -> Result<TypedLiteral, CheckError> {
        let prelude = prelude.ok_or(Unsupported("unchecked string prelude"))?;
        Ok(match self {
            Self::Text(text) => TypedLiteral {
                ty: prelude.string,
                bytes: text.into_bytes(),
            },
            Self::Bytes(bytes) => TypedLiteral {
                ty: prelude.byte_array,
                bytes,
            },
        })
    }
}
