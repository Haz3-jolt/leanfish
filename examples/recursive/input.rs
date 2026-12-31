use super::{Invalid, Malformed, Result, Unsupported};
use serde::de::{Deserialize, Deserializer, Error, MapAccess, SeqAccess, Visitor};
use serde_json::{Value, json};
use std::collections::HashMap;

pub struct Record(pub Value);

impl<'de> Deserialize<'de> for Record {
    fn deserialize<D: Deserializer<'de>>(input: D) -> std::result::Result<Self, D::Error> {
        input.deserialize_any(Strict)
    }
}

struct Strict;

impl<'de> Visitor<'de> for Strict {
    type Value = Record;

    fn expecting(&self, fmt: &mut std::fmt::Formatter) -> std::fmt::Result {
        fmt.write_str("an export value")
    }

    fn visit_str<E: Error>(self, value: &str) -> std::result::Result<Record, E> {
        Ok(Record(value.into()))
    }

    fn visit_u64<E: Error>(self, value: u64) -> std::result::Result<Record, E> {
        Ok(Record(value.into()))
    }

    fn visit_bool<E: Error>(self, value: bool) -> std::result::Result<Record, E> {
        Ok(Record(value.into()))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Record, A::Error> {
        let mut items = Vec::new();
        while let Some(Record(value)) = seq.next_element()? {
            items.push(value);
        }
        Ok(Record(Value::Array(items)))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Record, A::Error> {
        let mut items = serde_json::Map::new();
        while let Some((key, Record(value))) = map.next_entry()? {
            if items.insert(key, value).is_some() {
                return Err(Error::custom("duplicate key"));
            }
        }
        Ok(Record(Value::Object(items)))
    }
}

pub fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or(Malformed("expected array"))
}

pub fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .filter(|&id| id <= u32::MAX.into())
        .map(|id| id as usize)
        .ok_or(Malformed("expected index"))
}

pub fn keys(value: &Value, count: usize) -> Result<()> {
    if value.as_object().is_some_and(|map| map.len() == count) {
        Ok(())
    } else {
        Err(Malformed("unexpected fields"))
    }
}

#[derive(Debug)]
pub enum Node {
    Sort(usize),
    Var(usize),
    Const(usize, Vec<usize>),
    Pi(usize, usize),
    Lam(usize, usize),
    App(usize, usize),
}

#[derive(Default)]
pub struct Tables {
    names: HashMap<Value, usize>,
    levels: HashMap<Value, usize>,
    pub nodes: Vec<Node>,
}

impl Tables {
    pub fn name(&self, value: &Value) -> Result<usize> {
        let id = index(value)?;
        if id == 0 || id > self.names.len() {
            return Err(Malformed("anonymous or unknown name"));
        }
        Ok(id)
    }

    pub fn recursor(&self, owner: usize) -> Result<usize> {
        self.names
            .get(&json!({"str":"rec","pre":owner}))
            .copied()
            .ok_or(Invalid("missing recursor name"))
    }

    pub fn level(&self, key: Value) -> Result<usize> {
        self.levels
            .get(&key)
            .copied()
            .ok_or(Invalid("missing universe"))
    }

    pub fn expr(&self, value: &Value) -> Result<usize> {
        let id = index(value)?;
        if id >= self.nodes.len() {
            return Err(Malformed("unknown expression"));
        }
        Ok(id)
    }

    pub fn push(&mut self, record: &Value) -> Result<()> {
        keys(record, 2)?;
        if let Some(id) = record.get("in") {
            let name = if let Some(name) = record.get("str") {
                if name["str"]
                    .as_str()
                    .is_none_or(|text| text.is_empty() || text.contains('\0'))
                {
                    return Err(Unsupported("name component"));
                }
                name
            } else {
                index(&record["num"]["i"])?;
                &record["num"]
            };
            keys(name, 2)?;
            let next = self.names.len() + 1;
            if index(id)? != next || index(&name["pre"])? >= next {
                return Err(Malformed("name table"));
            }
            if self.names.insert(name.clone(), next).is_some() {
                return Err(Unsupported("aliased name"));
            }
        } else if let Some(id) = record.get("il") {
            let next = self.levels.len() + 1;
            if index(id)? != next {
                return Err(Malformed("level table"));
            }
            let key = if let Some(param) = record.get("param") {
                json!({"param":self.name(param)?})
            } else if let Some(succ) = record.get("succ") {
                if index(succ)? >= next {
                    return Err(Malformed("unknown universe"));
                }
                json!({"succ":succ})
            } else {
                return Err(Unsupported("universe form"));
            };
            if self.levels.insert(key, next).is_some() {
                return Err(Unsupported("aliased universe"));
            }
        } else if let Some(id) = record.get("ie") {
            if index(id)? != self.nodes.len() {
                return Err(Malformed("expression table"));
            }
            self.nodes.push(self.node(record)?);
        } else {
            return Err(Unsupported("record"));
        }
        Ok(())
    }

    fn node(&self, record: &Value) -> Result<Node> {
        let level = |value: &Value| {
            let id = index(value)?;
            if id > self.levels.len() {
                Err(Malformed("unknown universe"))
            } else {
                Ok(id)
            }
        };
        if let Some(sort) = record.get("sort") {
            Ok(Node::Sort(level(sort)?))
        } else if let Some(var) = record.get("bvar") {
            Ok(Node::Var(index(var)?))
        } else if let Some(constant) = record.get("const") {
            keys(constant, 2)?;
            let levels = array(&constant["us"])?
                .iter()
                .map(level)
                .collect::<Result<_>>()?;
            Ok(Node::Const(self.name(&constant["name"])?, levels))
        } else if let Some(app) = record.get("app") {
            keys(app, 2)?;
            Ok(Node::App(self.expr(&app["fn"])?, self.expr(&app["arg"])?))
        } else if let Some(binder) = record.get("lam").or_else(|| record.get("forallE")) {
            keys(binder, 4)?;
            if index(&binder["name"])? > self.names.len()
                || !matches!(
                    binder["binderInfo"].as_str(),
                    Some("implicit" | "default" | "strictImplicit" | "instImplicit")
                )
            {
                return Err(Malformed("binder"));
            }
            let domain = self.expr(&binder["type"])?;
            let body = self.expr(&binder["body"])?;
            if record.get("lam").is_some() {
                Ok(Node::Lam(domain, body))
            } else {
                Ok(Node::Pi(domain, body))
            }
        } else {
            Err(Unsupported("expression"))
        }
    }
}
