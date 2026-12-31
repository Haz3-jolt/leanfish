use super::input::{Node, Tables, array, index, keys};
use super::spine::{Branch, occurrences, recursive_index, slot, split, uniform_prefix};
use super::{Invalid, Malformed, Result, Unsupported};
use serde_json::{Value, json};
use std::collections::HashSet;

#[derive(Debug)]
pub struct Occurrence {
    pub indices: Vec<usize>,
}

#[derive(Debug)]
pub struct ConstructorEvidence {
    pub recursive_fields: Vec<(usize, Occurrence)>,
    pub result: Occurrence,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Domain {
    Sort(usize),
    Local(usize),
    Recursive,
}

fn domain(tables: &Tables, context: &[Domain], root: usize) -> Result<Domain> {
    match tables.nodes[root] {
        Node::Sort(0) => Ok(Domain::Sort(0)),
        Node::Sort(level) if tables.level(json!({"succ":0})).ok() == Some(level) => {
            Ok(Domain::Sort(1))
        }
        Node::Var(index) => {
            let local = slot(context.len(), index).ok_or(Invalid("unbound variable"))?;
            if !matches!(context[local], Domain::Sort(_)) {
                return Err(Invalid("binder domain is not a type"));
            }
            Ok(Domain::Local(local))
        }
        _ => Err(Unsupported("binder domain")),
    }
}

struct FamilyShape {
    owner: usize,
    parameters: Vec<Domain>,
    indices: Vec<Domain>,
    contains: Vec<bool>,
    prop: bool,
}

impl FamilyShape {
    fn read(tables: &Tables, ty: &Value) -> Result<Self> {
        let owner = tables.name(&ty["name"])?;
        if ty["all"] != json!([owner])
            || ty["numNested"] != 0
            || ty["isUnsafe"] != false
            || !array(&ty["levelParams"])?.is_empty()
        {
            return Err(Unsupported("family prerequisites"));
        }
        let params = index(&ty["numParams"])?;
        let count = index(&ty["numIndices"])?;
        if params > 2 || !(1..=2).contains(&count) {
            return Err(Unsupported("family arity"));
        }
        let mut root = tables.expr(&ty["type"])?;
        let mut parameters = Vec::new();
        for _ in 0..params + count {
            let Node::Pi(ty, body) = tables.nodes[root] else {
                return Err(Unsupported("family telescope"));
            };
            parameters.push(domain(tables, &parameters, ty)?);
            root = body;
        }
        let Domain::Sort(level) = domain(tables, &parameters, root)? else {
            return Err(Invalid("family result sort"));
        };
        let indices = parameters.split_off(params);
        let mut contains = vec![false; tables.nodes.len()];
        occurrences(&mut contains, |id| match tables.nodes[id] {
            Node::Const(name, _) if name == owner => Branch::Family,
            Node::App(left, right) | Node::Pi(left, right) | Node::Lam(left, right) => {
                Branch::Pair(left, right)
            }
            _ => Branch::Other,
        });
        Ok(Self {
            owner,
            parameters,
            indices,
            contains,
            prop: level == 0,
        })
    }

    fn check_occurrence(
        &self,
        tables: &Tables,
        root: usize,
        context: &[Domain],
    ) -> Result<Occurrence> {
        let nodes = &tables.nodes;
        let mut arguments = vec![0; self.parameters.len() + self.indices.len()];
        let (head, count) = split(root, &mut arguments, |id| match nodes[id] {
            Node::App(function, argument) => Some((function, argument)),
            _ => None,
        });
        match &nodes[head] {
            Node::Const(name, _) if *name != self.owner => {
                return Err(Unsupported("external head"));
            }
            Node::Const(_, levels) if !levels.is_empty() => return Err(Invalid("family universe")),
            Node::Const(..) if count != arguments.len() => return Err(Invalid("family arity")),
            Node::Const(..) => (),
            Node::Lam(..) => return Err(Unsupported("head reduction")),
            _ => return Err(Invalid("family head")),
        }
        let (prefix, suffix) = arguments.split_at(self.parameters.len());
        match uniform_prefix(context.len(), prefix, |id| match nodes[id] {
            Node::Var(index) => Some(index),
            _ => None,
        }) {
            Some(true) => (),
            Some(false) => return Err(Invalid("nonuniform parameter")),
            None => return Err(Unsupported("parameter conversion")),
        }
        if recursive_index(&self.contains, suffix) {
            return Err(Invalid("recursive occurrence in index"));
        }
        let mut indices = Vec::new();
        for (&argument, &expected) in suffix.iter().zip(&self.indices) {
            let actual = match nodes[argument] {
                Node::Var(index) => {
                    slot(context.len(), index).ok_or(Invalid("unbound variable"))?
                }
                Node::Sort(0) if expected != Domain::Sort(1) => return Err(Invalid("index type")),
                _ => return Err(Unsupported("index expression")),
            };
            let instantiated = match expected {
                Domain::Local(local) if local >= prefix.len() => {
                    Domain::Local(indices[local - prefix.len()])
                }
                other => other,
            };
            if context[actual] != instantiated {
                return Err(Invalid("index type"));
            }
            indices.push(actual);
        }
        Ok(Occurrence { indices })
    }

    fn check_constructor(
        &self,
        tables: &Tables,
        mut root: usize,
        fields: usize,
    ) -> Result<ConstructorEvidence> {
        if fields > 8 {
            return Err(Unsupported("field count"));
        }
        let mut context = Vec::new();
        let mut recursive_fields = Vec::new();
        for binder in 0..self.parameters.len() + fields {
            let Node::Pi(ty, body) = tables.nodes[root] else {
                return Err(Unsupported("constructor telescope"));
            };
            let checked = if let Some(&expected) = self.parameters.get(binder) {
                if domain(tables, &context, ty)? != expected {
                    return Err(Invalid("constructor parameter type"));
                }
                expected
            } else if self.contains[ty] {
                if !matches!(tables.nodes[ty], Node::App(..) | Node::Const(..)) {
                    return Err(Unsupported("indirect recursion"));
                }
                let occurrence = self.check_occurrence(tables, ty, &context)?;
                recursive_fields.push((binder - self.parameters.len(), occurrence));
                Domain::Recursive
            } else {
                let field = domain(tables, &context, ty)?;
                if !self.prop && field == Domain::Sort(1) {
                    return Err(Unsupported("field universe"));
                }
                field
            };
            context.push(checked);
            root = body;
        }
        Ok(ConstructorEvidence {
            recursive_fields,
            result: self.check_occurrence(tables, root, &context)?,
        })
    }
}

pub fn group(tables: &Tables, group: &Value) -> Result<Vec<ConstructorEvidence>> {
    keys(group, 3)?;
    array(&group["recs"])?;
    let [ty] = array(&group["types"])? else {
        return Err(Unsupported("single family required"));
    };
    keys(ty, 15)?;
    let family = FamilyShape::read(tables, ty)?;
    let ctors = array(&group["ctors"])?;
    let names = array(&ty["ctors"])?;
    if !(1..=8).contains(&ctors.len()) {
        return Err(Unsupported("constructor count"));
    }
    if names.len() != ctors.len() {
        return Err(Malformed("constructor count"));
    }
    let mut seen = HashSet::from([family.owner]);
    let mut evidence = Vec::new();
    for (position, ctor) in ctors.iter().enumerate() {
        keys(ctor, 8)?;
        if ctor["isUnsafe"] != false {
            return Err(Unsupported("unsafe constructor"));
        }
        if ctor["name"] != names[position]
            || !seen.insert(tables.name(&ctor["name"])?)
            || ctor["induct"] != family.owner
            || ctor["cidx"] != position
            || ctor["numParams"] != family.parameters.len()
            || ctor["levelParams"] != ty["levelParams"]
        {
            return Err(Malformed("constructor header"));
        }
        evidence.push(family.check_constructor(
            tables,
            tables.expr(&ctor["type"])?,
            index(&ctor["numFields"])?,
        )?);
    }
    Ok(evidence)
}
