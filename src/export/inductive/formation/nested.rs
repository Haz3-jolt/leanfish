use super::*;
use specialize::{Block, Call, Decl, Head, OccurrenceView, Origin, Term, specialize};

#[cfg(not(kani))]
#[allow(dead_code)]
#[path = "../../recursive/field.rs"]
mod field;
#[allow(dead_code)]
mod rules;
mod specialize;

#[cfg(kani)]
use rules::field;

mod discover;
#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

const LIMIT: CheckError = Unsupported("nested inductive recursors");
const MISMATCH: CheckError = Invalid("nested inductive recursor");

struct Container {
    name: NameId,
    block: Block,
    uniform: Vec<Term>,
}

impl Container {
    fn prefix(&self, name: u32) -> Term {
        Term::Call(Call {
            head: Head::Original(name),
            levels: self.block.levels.clone(),
            args: self.uniform.clone(),
        })
    }
}

struct Auxiliary {
    name: NameId,
    constructors: Vec<(NameId, ExprId)>,
}

pub(super) struct Plan {
    restored: Vec<(NameId, ExprId)>,
    families: Vec<Auxiliary>,
}

struct Instance {
    origin: Origin,
    base: LevelId,
    sort: LevelId,
    containers: Vec<Container>,
}

impl Instance {
    fn emit(&self, arena: &mut Arena, term: &Term) -> Check<ExprId> {
        let node = match term {
            Term::Var(index) => Expr::BVar(*index),
            Term::Sort(1) => Expr::Sort(self.sort),
            Term::Pi(domain, body) => Expr::Pi {
                domain: self.emit(arena, domain)?,
                body: self.emit(arena, body)?,
            },
            Term::Call(Call {
                head: Head::Original(name),
                levels,
                args,
            }) => {
                let levels = match levels.as_slice() {
                    [] => vec![],
                    [0] => vec![self.base],
                    _ => return Err(LIMIT),
                };
                let mut function = arena.temporary(Expr::Const {
                    name: NameId(*name),
                    levels: levels.into_boxed_slice(),
                })?;
                for arg in args {
                    let argument = self.emit(arena, arg)?;
                    function = arena.temporary(Expr::App { function, argument })?;
                }
                return Ok(function);
            }
            _ => return Err(LIMIT),
        };
        arena.temporary(node)
    }

    fn plan(&self, arena: &mut Arena) -> Check<Plan> {
        let views = self
            .containers
            .iter()
            .map(|container| OccurrenceView {
                origin: &self.origin,
                block: Some(&container.block),
                member: container.name.0,
                uniform: &container.uniform,
                site: container.prefix(container.name.0),
                locals: 0,
            })
            .collect::<Vec<_>>();
        let mapping = specialize(&views)?;
        let mut generated = mapping.declarations.iter();
        let mut restored = Vec::new();
        let mut families = Vec::new();
        for container in &self.containers {
            let mut constructors = Vec::new();
            let mut owner = None;
            for decl in &container.block.declarations {
                let auxiliary = generated.next().ok_or(LIMIT)?;
                let name = NameId(decl.name);
                let prefix = container.prefix(decl.name);
                restored.push((name, self.emit(arena, &prefix)?));
                let mut body = &auxiliary.ty;
                for param in &self.origin.parameters {
                    let Term::Pi(domain, rest) = body else {
                        return Err(LIMIT);
                    };
                    if domain.as_ref() != param {
                        return Err(LIMIT);
                    }
                    body = rest;
                }
                let mut original = mapping.restore(body, 0)?;
                if mapping.forward(&original, 0)? != *body {
                    return Err(LIMIT);
                }
                if decl.owner.is_none() {
                    if original != Term::Sort(1) || auxiliary.owner.is_some() {
                        return Err(LIMIT);
                    }
                    owner = Some(&auxiliary.name);
                } else {
                    if auxiliary.owner.as_ref() != owner {
                        return Err(LIMIT);
                    }
                    for param in self.origin.parameters.iter().rev() {
                        original = Term::Pi(Box::new(param.clone()), Box::new(original));
                    }
                    constructors.push((name, self.emit(arena, &original)?));
                }
            }
            families.push(Auxiliary {
                name: container.name,
                constructors,
            });
        }
        Ok(Plan { restored, families })
    }
}

pub(super) fn prepare(
    input: &Inductive,
    decoder: &Decoder<impl BufRead>,
    arena: &mut Arena,
    declarations: &Declarations,
) -> Check<Plan> {
    let [Object(family)] = input.types.as_slice() else {
        return Err(LIMIT);
    };
    if family.num_indices != 0
        || family.num_params > 2
        || !family.has_large_elim
        || family.is_impredicative
        || family.is_unsafe
        || input.ctors.len() > 64
    {
        return Err(LIMIT);
    }
    let instance = discover::collect(input, family, decoder, arena, declarations)?;
    let motives = 1 + instance.containers.len();
    let minors = input.ctors.len()
        + instance
            .containers
            .iter()
            .map(|container| container.block.declarations.len() - 1)
            .sum::<usize>();
    if family.num_nested as usize != motives - 1 || input.recs.len() != motives {
        return Err(MISMATCH);
    }
    for Object(rec) in &input.recs {
        if rec.is_unsafe
            || rec.k
            || rec.num_indices != 0
            || rec.num_params != family.num_params
            || rec.num_motives as usize != motives
            || rec.num_minors as usize != minors
        {
            return Err(MISMATCH);
        }
    }
    instance.plan(arena)
}

impl Plan {
    pub(super) fn complete(
        self,
        formation: &mut Formation<'_>,
        decoder: &Decoder<impl BufRead>,
        recs: &mut HashMap<NameId, &Recursor>,
    ) -> Check<()> {
        let group = &mut formation.group;
        group.restored = self.restored;
        let arena = formation.terms.arena;
        let mut rules = Vec::new();
        for (offset, aux) in self.families.iter().enumerate() {
            let component = Component::Str(format!("rec_{}", offset + 1));
            let key = decoder
                .canonical
                .get(&(group.families[0].name, component))
                .ok_or(MISMATCH)?;
            let rec = recs.remove(key).ok_or(MISMATCH)?;
            let signature = rec.decl.signature(decoder, arena)?;
            if signature.params != group.families[0].rec.params
                || rec.rules.len() != aux.constructors.len()
            {
                return Err(MISMATCH);
            }
            group.families.push(Family {
                name: aux.name,
                indices: Vec::new(),
                rec: signature,
                branches: Vec::new(),
            });
            rules.push(&rec.rules);
        }
        if !recs.is_empty() {
            return Err(MISMATCH);
        }
        for (offset, (aux, rules)) in self.families.into_iter().zip(rules).enumerate() {
            let owner = offset + 1;
            for ((name, ty), Object(rule)) in aux.constructors.into_iter().zip(rules) {
                let signature = Signature {
                    name,
                    ty,
                    params: formation.group.levels.clone(),
                    body: None,
                    inductive: None,
                    recursor: None,
                };
                let branch = formation.constructor(
                    owner,
                    signature,
                    Some(arena.resolve(rule.rhs)?),
                    false,
                )?;
                if decoder.name(rule.ctor)? != name || rule.nfields as usize != branch.fields.len()
                {
                    return Err(MISMATCH);
                }
                formation.group.families[owner].branches.push(branch);
            }
        }
        Ok(())
    }
}
