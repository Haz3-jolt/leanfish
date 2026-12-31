use crate::CheckError::{self, Invalid, Unsupported};
use std::collections::HashMap;
use std::hash::Hash;

#[path = "structure/schema.rs"]
mod schema;
pub use schema::Node;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Signature<Name, Id> {
    pub name: Name,
    pub params: Vec<Name>,
    pub ty: Id,
}

#[derive(Clone)]
pub struct Group<Name, Id> {
    pub family: Signature<Name, Id>,
    pub constructor: Signature<Name, Id>,
    pub recursor: Signature<Name, Id>,
    pub rhs: Id,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_fields: u32,
    pub safe: bool,
    pub recursive: bool,
    pub large_elim: bool,
    pub ordinary: bool,
}

pub struct CheckedGroup<Name, Id>([Signature<Name, Id>; 3]);

impl<Name: Copy + Eq, Id: Copy + Eq> Group<Name, Id> {
    pub fn check(
        self,
        read: impl Fn(Id) -> Option<Node<Name, Id>>,
    ) -> Result<CheckedGroup<Name, Id>, CheckError> {
        if self.num_params != 1 || self.num_indices != 0 || self.num_fields != 1 {
            return Err(Unsupported("structure shape"));
        }
        if !self.safe || self.recursive || !self.ordinary || !self.large_elim {
            return Err(Unsupported("structure elimination mode"));
        }
        let Self {
            family,
            constructor,
            recursor,
            rhs,
            ..
        } = self;
        if family.name == constructor.name
            || family.name == recursor.name
            || constructor.name == recursor.name
        {
            return Err(Invalid("duplicate structure member"));
        }
        let universe = match family.params.as_slice() {
            [] => None,
            [level] => Some(*level),
            _ => return Err(Unsupported("structure universes")),
        };
        let Some((&target, remaining)) = recursor.params.split_first() else {
            return Err(Invalid("missing elimination universe"));
        };
        if remaining != family.params
            || constructor.params != family.params
            || Some(target) == universe
        {
            return Err(Invalid("inconsistent structure universes"));
        }
        let schema = schema::Schema {
            family: family.name,
            constructor: constructor.name,
            universe,
            target,
        };
        let arity = schema
            .formation(&read, family.ty, constructor.ty)
            .ok_or(Unsupported("structure formation or field"))?;
        schema
            .elimination(&read, arity, recursor.ty, rhs)
            .ok_or(Invalid("structure eliminator or rule"))?;
        Ok(CheckedGroup([family, constructor, recursor]))
    }
}

impl<Name: Copy + Eq + Hash, Id> CheckedGroup<Name, Id> {
    pub fn publish<Entry: From<Signature<Name, Id>>>(
        self,
        declarations: &mut HashMap<Name, Entry>,
    ) -> Result<(), CheckError> {
        if self
            .0
            .iter()
            .any(|member| declarations.contains_key(&member.name))
        {
            return Err(Invalid("duplicate declaration"));
        }
        declarations.extend(self.0.map(|member| (member.name, member.into())));
        Ok(())
    }
}
