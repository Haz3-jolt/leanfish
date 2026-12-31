use super::field::{Field, Head, classify};
use super::input::{Node, Tables, array, index, keys};
use super::recursive::schema::Family;
use super::rules::{Failure, Instance, Sort, Use, eligibility, occurrence};
use super::{Invalid, Result, Unsupported, check};
use serde_json::{Value, json};
use std::collections::HashSet;

struct Signature {
    name: usize,
    levels: Vec<usize>,
    parameters: usize,
    domain: Sort,
    result: Sort,
}

struct Constructor {
    name: usize,
    fields: Vec<usize>,
}

pub(super) struct Container {
    signature: Signature,
    mask: u8,
    checked: Option<Family>,
}

#[derive(Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct NestedOccurrence {
    pub container: usize,
    pub levels: Vec<usize>,
    pub position: usize,
    pub arguments: Vec<Field>,
    pub family: usize,
    pub family_levels: Vec<usize>,
    pub parameters: usize,
    pub constructor: usize,
    pub depth: usize,
    pub application: usize,
}

fn sort(tables: &Tables, id: usize, levels: &[usize]) -> Result<Sort> {
    let level = levels.first().copied().unwrap_or(0);
    match tables.nodes[id] {
        Node::Sort(0) => Ok(Sort::Prop),
        Node::Sort(actual) if tables.level(json!({"succ":level})) == Ok(actual) => {
            Ok(Sort::Type(level))
        }
        _ => Err(Unsupported("unresolved sort")),
    }
}

impl Signature {
    fn head(&self, tables: &Tables, id: usize) -> Head {
        match &tables.nodes[id] {
            Node::Var(index) => Head::Variable(*index),
            Node::Const(owner, us) if *owner == self.name && *us == self.levels => Head::Family,
            Node::App(function, arg) => Head::Application(*function, *arg),
            _ => Head::Other,
        }
    }

    fn direct(&self, tables: &Tables, root: usize, prior: usize) -> Option<Field> {
        classify(root, self.parameters, prior, |id| self.head(tables, id))
    }

    fn nonuniform(&self, tables: &Tables, mut root: usize, prior: usize) -> bool {
        if self.direct(tables, root, prior) == Some(Field::Recursive) {
            return false;
        }
        for _ in 0..self.parameters {
            let Node::App(function, arg) = tables.nodes[root] else {
                break;
            };
            if !matches!(tables.nodes[arg], Node::Var(_))
                && self.direct(tables, arg, prior) != Some(Field::Recursive)
            {
                return false;
            }
            root = function;
        }
        self.head(tables, root) == Head::Family
    }
}

fn telescopes(tables: &Tables, group: &Value) -> Result<(Signature, Vec<Constructor>)> {
    keys(group, 3)?;
    let [ty] = array(&group["types"])? else {
        return Err(Unsupported("mutual group"));
    };
    if ty["numIndices"] != 0 || ty["isUnsafe"] != false {
        return Err(Unsupported("indexed or unsafe family"));
    }
    let name = tables.name(&ty["name"])?;
    let levels = match array(&ty["levelParams"])? {
        [] => vec![],
        [param] => vec![
            tables
                .level(json!({"param":tables.name(param)?}))
                .map_err(|_| Unsupported("unresolved level"))?,
        ],
        _ => return Err(Unsupported("universe telescope")),
    };
    let mut root = tables.expr(&ty["type"])?;
    let mut domains = Vec::new();
    while let Node::Pi(domain, body) = tables.nodes[root] {
        if domains.len() == 2 {
            return Err(Unsupported("parameter bound"));
        }
        domains.push(sort(tables, domain, &levels)?);
        root = body;
    }
    let result = sort(tables, root, &levels)?;
    let domain = domains.first().copied().unwrap_or(result);
    if domains.iter().any(|&other| other != domain) {
        return Err(Unsupported("mixed parameters"));
    }
    let parameters = domains.len();
    let signature = Signature {
        name,
        levels,
        parameters,
        domain,
        result,
    };
    let ctors = array(&group["ctors"])?;
    let listed = array(&ty["ctors"])?;
    if ctors.len() > 8 || ctors.is_empty() {
        return Err(Unsupported("constructor bound"));
    }
    if ty["all"] != json!([name]) || ty["numParams"] != parameters || listed.len() != ctors.len() {
        return Err(Invalid("family metadata"));
    }
    let mut names = HashSet::from([name]);
    let mut constructors = Vec::new();
    for (position, ctor) in ctors.iter().enumerate() {
        let id = tables.name(&ctor["name"])?;
        if !names.insert(id)
            || listed[position] != id
            || ctor["induct"] != name
            || ctor["cidx"] != position
            || ctor["levelParams"] != ty["levelParams"]
            || ctor["numParams"] != parameters
            || ctor["isUnsafe"] != false
        {
            return Err(Invalid("constructor metadata"));
        }
        let mut root = tables.expr(&ctor["type"])?;
        for expected in &domains {
            let Node::Pi(arg, body) = tables.nodes[root] else {
                return Err(Invalid("missing parameter"));
            };
            if sort(tables, arg, &signature.levels)? != *expected {
                return Err(Invalid("parameter type"));
            }
            root = body;
        }
        let mut fields = Vec::new();
        while let Node::Pi(field, body) = tables.nodes[root] {
            if fields.len() == 8 {
                return Err(Unsupported("field bound"));
            }
            fields.push(field);
            root = body;
        }
        if index(&ctor["numFields"])? != fields.len() {
            return Err(Invalid("field count"));
        }
        if signature.direct(tables, root, fields.len()) != Some(Field::Recursive) {
            return Err(Unsupported("constructor result"));
        }
        constructors.push(Constructor { name: id, fields });
    }
    Ok((signature, constructors))
}

pub(super) fn check_container(tables: &Tables, group: &Value) -> Result<Container> {
    if group["types"][0]["numNested"] != 0 {
        return Err(Unsupported("missing prior container"));
    }
    let (signature, constructors) = telescopes(tables, group)?;
    let mut mask =
        eligibility(signature.parameters, &[]).map_err(|_| Unsupported("container parameters"))?;
    let full = mask;
    for ctor in constructors {
        let mut uses = Vec::new();
        for (prior, field) in ctor.fields.into_iter().enumerate() {
            let direct = |root| signature.direct(tables, root, prior);
            uses.push(if direct(field).is_some() {
                Use::Direct
            } else if let Node::Pi(domain, body) = tables.nodes[field]
                && let Some(Field::Parameter(slot)) = direct(domain)
                && matches!(
                    signature.direct(tables, body, prior + 1),
                    Some(Field::Parameter(_))
                )
            {
                Use::Domain(slot)
            } else if signature.nonuniform(tables, field, prior) {
                Use::Nonuniform
            } else {
                Use::Unknown
            });
        }
        mask &= eligibility(signature.parameters, &uses).map_err(|reason| match reason {
            Failure::Nonuniform => Invalid("nonuniform container parameter"),
            _ => Unsupported("container field"),
        })?;
    }
    let checked =
        if mask == full && signature.result == signature.domain && signature.result != Sort::Prop {
            if array(&group["recs"])?.is_empty() {
                return Err(Unsupported("missing prior recursor"));
            }
            Some(check::group(tables, group)?)
        } else {
            None
        };
    Ok(Container {
        signature,
        mask,
        checked,
    })
}

fn classify_nested(
    tables: &Tables,
    family: &Signature,
    container: &Container,
    constructor: usize,
    prior: usize,
    mut field: usize,
) -> Result<NestedOccurrence> {
    let signature = &container.signature;
    let mut args = Vec::new();
    for _ in 0..signature.parameters {
        let Node::App(function, arg) = tables.nodes[field] else {
            return Err(Unsupported("container application"));
        };
        args.push(arg);
        field = function;
    }
    args.reverse();
    let Node::Const(name, levels) = &tables.nodes[field] else {
        return Err(Unsupported("container head"));
    };
    if *name != signature.name || levels.len() != signature.levels.len() {
        return Err(Unsupported("unknown container instance"));
    }
    let level = levels.first().copied().unwrap_or(0);
    if level != 0 && !family.levels.contains(&level) && tables.level(json!({"succ":0})) != Ok(level)
    {
        return Err(Unsupported("unresolved instance level"));
    }
    let instantiate = |sort| match sort {
        Sort::Prop => Sort::Prop,
        Sort::Type(_) => Sort::Type(level),
    };
    let instance = Instance {
        checked: container.checked.is_some() && family.result == family.domain,
        mask: container.mask,
        domain: instantiate(signature.domain),
        result: instantiate(signature.result),
    };
    if args
        .iter()
        .any(|&arg| family.nonuniform(tables, arg, prior))
    {
        return Err(Invalid("nonuniform family parameter"));
    }
    let selection = occurrence(
        instance,
        family.result,
        family.parameters,
        prior,
        &args,
        |id| family.head(tables, id),
    )
    .map_err(|reason| match reason {
        Failure::Negative => Invalid("negative container position"),
        Failure::Proposition => Invalid("proposition container"),
        Failure::Universe => Invalid("container universe"),
        _ => Unsupported("nested application"),
    })?;
    Ok(NestedOccurrence {
        container: *name,
        levels: levels.clone(),
        position: selection.position,
        arguments: selection.arguments.into_iter().flatten().collect(),
        family: family.name,
        family_levels: family.levels.clone(),
        parameters: family.parameters,
        constructor,
        depth: family.parameters + prior,
        application: args[selection.position],
    })
}

pub(super) fn check_family(
    tables: &Tables,
    container: &Container,
    group: &Value,
) -> Result<NestedOccurrence> {
    let (family, constructors) = telescopes(tables, group)?;
    if group["types"][0]["numNested"] != 1 {
        return Err(Unsupported("nested count"));
    }
    if family.name == container.signature.name
        || container.checked.as_ref().is_some_and(|prior| {
            prior
                .names()
                .any(|id| id == family.name || constructors.iter().any(|ctor| ctor.name == id))
        })
    {
        return Err(Invalid("duplicate declaration"));
    }
    let mut evidence = None;
    for ctor in constructors {
        for (prior, &field) in ctor.fields.iter().enumerate() {
            if family.direct(tables, field, prior).is_some() {
                continue;
            }
            if let Node::Pi(domain, _) = tables.nodes[field]
                && (family.direct(tables, domain, prior) == Some(Field::Recursive)
                    || classify_nested(tables, &family, container, ctor.name, prior, domain)
                        .is_ok())
            {
                return Err(Invalid("negative recursive occurrence"));
            }
            if evidence.is_some() {
                return Err(Unsupported("multiple nested fields"));
            }
            evidence = Some(classify_nested(
                tables, &family, container, ctor.name, prior, field,
            )?);
        }
    }
    evidence.ok_or(Unsupported("no nested occurrence"))
}
