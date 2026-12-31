use super::{CheckError, Field, Line, Malformed, Unsupported};
use crate::term::{Arena, Expr, ExprId};
use serde::de::{Error, IgnoredAny, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

#[derive(Deserialize)]
#[serde(field_identifier, rename_all = "camelCase")]
enum Key {
    Meta,
    In,
    Il,
    Ie,
    Str,
    Num,
    Succ,
    Max,
    Param,
    Sort,
    Bvar,
    ForallE,
    Lam,
    App,
    Const,
    Def,
    Thm,
    #[serde(other)]
    Other,
}

fn field<'de, M: MapAccess<'de>>(key: Key, map: &mut M) -> Result<Option<Field>, M::Error> {
    Ok(Some(match key {
        Key::In => Field::In(map.next_value()?),
        Key::Il => Field::Il(map.next_value()?),
        Key::Ie => Field::Ie(map.next_value()?),
        Key::Str => Field::Str(map.next_value()?),
        Key::Num => Field::Num(map.next_value()?),
        Key::Succ => Field::Succ(map.next_value()?),
        Key::Max => Field::Max(map.next_value()?),
        Key::Param => Field::Param(map.next_value()?),
        Key::Sort => Field::Sort(map.next_value()?),
        Key::Bvar => Field::Bvar(map.next_value()?),
        Key::ForallE => Field::ForallE(map.next_value()?),
        Key::Lam => Field::Lam(map.next_value()?),
        Key::App => Field::App(map.next_value()?),
        Key::Const => Field::Const(map.next_value()?),
        Key::Other => {
            map.next_value::<IgnoredAny>()?;
            return Ok(None);
        }
        Key::Meta | Key::Def | Key::Thm => return Err(M::Error::custom("unexpected field")),
    }))
}

struct Body;

impl<'de> Visitor<'de> for Body {
    type Value = Option<Line>;

    fn expecting(&self, fmt: &mut std::fmt::Formatter) -> std::fmt::Result {
        fmt.write_str("a 3.1.0 body record")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
        let line = match map.next_key()? {
            Some(Key::Def) => Some(Line::Definition {
                def: map.next_value()?,
            }),
            Some(Key::Thm) => Some(Line::Theorem {
                thm: map.next_value()?,
            }),
            Some(key) => {
                let first = field(key, &mut map)?;
                let Some(second) = map.next_key()? else {
                    return match first {
                        None => Ok(None),
                        Some(_) => Err(M::Error::custom("missing field")),
                    };
                };
                match (first, field(second, &mut map)?) {
                    (Some(first), Some(second)) => Some(
                        Line::indexed(first, second)
                            .ok_or_else(|| M::Error::custom("invalid index"))?,
                    ),
                    (None, Some(Field::Ie(_) | Field::Il(_) | Field::In(_)))
                    | (Some(Field::Ie(_) | Field::Il(_) | Field::In(_)), None) => None,
                    _ => return Err(M::Error::custom("invalid record")),
                }
            }
            None => return Err(M::Error::custom("empty record")),
        };
        if map.next_key::<IgnoredAny>()?.is_some() {
            return Err(M::Error::custom("extra field"));
        }
        Ok(line)
    }
}

fn simple_value(arena: &Arena, mut value: ExprId) -> bool {
    while let Expr::Lam { body, .. } = arena.get(value) {
        value = *body;
    }
    matches!(arena.get(value), Expr::Sort(_) | Expr::BVar(_))
}

pub(super) fn decode(input: &str, arena: &Arena) -> Result<Line, CheckError> {
    let mut parser = serde_json::Deserializer::from_str(input);
    let line = parser
        .deserialize_map(Body)
        .and_then(|line| parser.end().map(|()| line));
    let line = line
        .map_err(|_| Malformed("invalid export record"))?
        .ok_or(Unsupported("3.1.0 record"))?;
    if let Line::Definition { def } = &line
        && !def.0.level_params.is_empty()
        && !simple_value(arena, arena.resolve(def.0.value)?)
    {
        return Err(Unsupported("3.1.0 polymorphic definition value"));
    }
    Ok(line)
}
