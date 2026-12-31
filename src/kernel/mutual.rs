#[path = "../export/inductive/arity.rs"]
mod arity;
#[path = "mutual/rules.rs"]
mod rules;

use super::{Invalid, Malformed, Result, Unsupported, input::Node};
pub use rules::{Application, Domain, Level};
use std::collections::HashSet;

pub struct Declaration {
    pub name: usize,
    pub universes: Vec<usize>,
    pub params: usize,
    pub extra: usize,
    pub ty: usize,
}

pub struct Member {
    pub decl: Declaration,
    pub recursor: usize,
    pub constructors: Vec<Declaration>,
}

pub struct FamilyInput<'a> {
    pub members: &'a [Member],
    pub nodes: &'a [Node],
    pub levels: &'a [Level],
    pub occupied: &'a dyn Fn(usize) -> bool,
}

pub struct CheckedConstructor {
    pub name: usize,
    pub fields: Vec<Domain>,
    pub result: Application,
}

pub struct CheckedMember {
    pub name: usize,
    pub sort: Level,
    pub indices: Vec<Domain>,
    pub constructors: Vec<CheckedConstructor>,
}

pub struct ValidatedFamily {
    universes: Vec<usize>,
    parameters: Vec<Domain>,
    members: Vec<CheckedMember>,
}

impl ValidatedFamily {
    pub fn universes(&self) -> &[usize] {
        &self.universes
    }

    pub fn parameters(&self) -> &[Domain] {
        &self.parameters
    }

    pub fn members(&self) -> &[CheckedMember] {
        &self.members
    }
}

struct Header {
    name: usize,
    parameters: Vec<Domain>,
    indices: Vec<Domain>,
    sort: Level,
}

struct FamilyScope<'a> {
    input: &'a FamilyInput<'a>,
    headers: &'a [Header],
}

fn slot(depth: usize, index: usize) -> Result<usize> {
    rules::slot(depth, index).ok_or(Invalid("unbound mutual variable"))
}

impl FamilyInput<'_> {
    fn level(&self, id: usize) -> Result<Level> {
        let level = *self
            .levels
            .get(id)
            .ok_or(Malformed("unknown mutual level"))?;
        if level.parameter != 0 && !self.members[0].decl.universes.contains(&level.parameter) {
            return Err(Invalid("unbound mutual universe"));
        }
        Ok(level)
    }

    fn binder(&self, id: usize, context: &[Domain]) -> Result<Domain> {
        match self.nodes[id] {
            Node::Sort(level) => Ok(Domain::Sort(self.level(level)?)),
            Node::Var(index) => {
                let position = slot(context.len(), index)?;
                if !matches!(context[position], Domain::Sort(_)) {
                    return Err(Invalid("binder is not a type"));
                }
                Ok(Domain::Local(position))
            }
            Node::Const(name, _) if self.members.iter().any(|member| member.decl.name == name) => {
                Err(Invalid("family in header"))
            }
            _ => Err(Unsupported("mutual binder domain")),
        }
    }

    fn telescope(&self, decl: &Declaration) -> Result<(Vec<Domain>, usize)> {
        let first = &self.members[0].decl;
        if decl.ty >= self.nodes.len() {
            return Err(Malformed("unknown mutual type"));
        }
        if decl.params != first.params {
            return Err(Invalid("mutual declaration parameters"));
        }
        let (arity, end) = arity::telescope(decl.ty, |id| match self.nodes[id] {
            Node::Pi(_, body) => Some(body),
            _ => None,
        });
        if arity > 64 {
            return Err(Unsupported("mutual telescope bound"));
        }
        let expected = decl
            .params
            .checked_add(decl.extra)
            .ok_or(Invalid("mutual telescope length"))? as u64;
        if arity != expected {
            if matches!(self.nodes[end], Node::App(..)) && arity < expected {
                return Err(Unsupported("mutual telescope reduction"));
            }
            return Err(Invalid("mutual telescope length"));
        }
        let mut context = Vec::new();
        let mut root = decl.ty;
        for _ in 0..decl.params {
            let Node::Pi(domain, body) = self.nodes[root] else {
                unreachable!()
            };
            context.push(self.binder(domain, &context)?);
            root = body;
        }
        Ok((context, root))
    }

    fn header(&self, member: &Member, first: Option<&Header>) -> Result<Header> {
        let decl = &member.decl;
        let (mut parameters, mut root) = self.telescope(decl)?;
        while let Node::Pi(domain, body) = self.nodes[root] {
            parameters.push(self.binder(domain, &parameters)?);
            root = body;
        }
        let indices = parameters.split_off(decl.params);
        let Node::Sort(level) = self.nodes[root] else {
            return Err(Unsupported("mutual result sort"));
        };
        let sort = self.level(level)?;
        if sort.offset == 0 {
            return Err(Unsupported("possibly propositional family"));
        }
        if let Some(first) = first
            && !rules::agrees(
                &self.members[0].decl.universes,
                &first.parameters,
                first.sort,
                &decl.universes,
                &parameters,
                sort,
            )
        {
            return Err(Invalid("mutual family disagreement"));
        }
        Ok(Header {
            name: decl.name,
            parameters,
            indices,
            sort,
        })
    }
}

impl FamilyScope<'_> {
    fn application(
        &self,
        mut root: usize,
        context: &[Domain],
        owner: Option<usize>,
    ) -> Result<Application> {
        let nodes = self.input.nodes;
        let mut arguments = Vec::new();
        while let Node::App(head, arg) = nodes[root] {
            if arguments.len() == 64 {
                return Err(Unsupported("mutual application bound"));
            }
            let Node::Var(index) = nodes[arg] else {
                return Err(Unsupported("non-variable mutual argument"));
            };
            arguments.push(slot(context.len(), index)?);
            root = head;
        }
        arguments.reverse();
        let Node::Const(target, levels) = &nodes[root] else {
            return Err(Unsupported("mutual application head"));
        };
        let header = self
            .headers
            .iter()
            .find(|header| header.name == *target)
            .ok_or(Unsupported("not a staged family type"))?;
        let universes = &self.input.members[0].decl.universes;
        if levels.len() != universes.len() {
            return Err(Invalid("mutual level arity"));
        }
        for (&id, &parameter) in levels.iter().zip(universes) {
            if self.input.level(id)?
                != (Level {
                    parameter,
                    offset: 0,
                })
            {
                return Err(Invalid("mutual universe instantiation"));
            }
        }
        if !rules::uniform(
            owner.unwrap_or(*target),
            *target,
            header.parameters.len(),
            header.indices.len(),
            &arguments,
        ) {
            return Err(match owner {
                Some(name) if name != *target => Invalid("constructor result owner"),
                Some(_) => Invalid("constructor result arguments"),
                None => Unsupported("nonuniform or nested mutual field"),
            });
        }
        for (index, domain) in header.indices.iter().enumerate() {
            let position = header.parameters.len() + index;
            let actual = &context[arguments[position]];
            if !rules::index_matches(domain, actual, &arguments[..position]) {
                return Err(Invalid("mutual index type"));
            }
        }
        Ok(Application {
            target: *target,
            arguments,
        })
    }

    fn field(&self, id: usize, context: &[Domain]) -> Result<Domain> {
        if matches!(self.input.nodes[id], Node::Const(..) | Node::App(..)) {
            return Ok(Domain::Direct(self.application(id, context, None)?));
        }
        let domain = self.input.binder(id, context)?;
        let level = match domain {
            Domain::Sort(mut level) => {
                level.offset += 1;
                level
            }
            Domain::Local(position) => {
                let Domain::Sort(level) = context[position] else {
                    unreachable!()
                };
                level
            }
            Domain::Direct(_) => unreachable!(),
        };
        let sort = self.headers[0].sort;
        if level.offset > sort.offset || (level.parameter != 0 && level.parameter != sort.parameter)
        {
            return Err(Unsupported("mutual field universe bound"));
        }
        Ok(domain)
    }

    fn constructor(&self, owner: usize, decl: &Declaration) -> Result<CheckedConstructor> {
        let (mut context, mut root) = self.input.telescope(decl)?;
        if decl.universes != self.input.members[0].decl.universes
            || context != self.headers[0].parameters
        {
            return Err(Invalid("constructor parameters"));
        }
        while let Node::Pi(domain, body) = self.input.nodes[root] {
            context.push(self.field(domain, &context)?);
            root = body;
        }
        let result = self.application(root, &context, Some(owner))?;
        Ok(CheckedConstructor {
            name: decl.name,
            fields: context.split_off(decl.params),
            result,
        })
    }
}

pub fn validate_family(input: &FamilyInput<'_>) -> Result<ValidatedFamily> {
    if !(2..=64).contains(&input.members.len()) {
        return Err(Unsupported("mutual family size"));
    }
    for (id, node) in input.nodes.iter().enumerate() {
        if let Node::Pi(left, right) | Node::Lam(left, right) | Node::App(left, right) = *node
            && (left >= id || right >= id)
        {
            return Err(Malformed("unresolved mutual expression"));
        }
    }
    let universes = &input.members[0].decl.universes;
    let mut seen = HashSet::new();
    if universes.iter().any(|&id| id == 0 || !seen.insert(id)) {
        return Err(Invalid("mutual universe parameters"));
    }
    seen.clear();
    for member in input.members {
        let names = [member.decl.name, member.recursor]
            .into_iter()
            .chain(member.constructors.iter().map(|decl| decl.name));
        for name in names {
            if name == 0 || !seen.insert(name) || (input.occupied)(name) {
                return Err(Invalid("declaration collision"));
            }
        }
    }
    let (mut headers, bodies) = rules::staged(
        input.members,
        |member, first| input.header(member, first),
        |member, headers| {
            let scope = FamilyScope { input, headers };
            member
                .constructors
                .iter()
                .map(|ctor| scope.constructor(member.decl.name, ctor))
                .collect()
        },
    )?;
    let parameters = std::mem::take(&mut headers[0].parameters);
    let members = headers
        .into_iter()
        .zip(bodies)
        .map(|(header, constructors)| CheckedMember {
            name: header.name,
            sort: header.sort,
            indices: header.indices,
            constructors,
        })
        .collect();
    Ok(ValidatedFamily {
        universes: universes.clone(),
        parameters,
        members,
    })
}
