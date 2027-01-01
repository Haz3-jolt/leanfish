use super::*;
use field::{Field, Head as Node};
use rules::{Sort, Use};

fn telescope(terms: &Terms<'_>, family: &Signature) -> Check<(Vec<ExprId>, LevelId, LevelId)> {
    let (domains, result) = terms.telescope(family.ty, false)?;
    let Expr::Sort(sort) = *terms.arena.get(result) else {
        return Err(LIMIT);
    };
    let Some(Level::Succ(base)) = terms.arena.levels.get(sort) else {
        return Err(LIMIT);
    };
    if !domains
        .iter()
        .all(|&id| terms.arena.get(id) == &Expr::Sort(sort))
        || !(family.params.is_empty() && base == LevelId::ZERO
            || matches!(terms.arena.levels.get(base), Some(Level::Param(name)) if family.params == [name]))
    {
        return Err(LIMIT);
    }
    Ok((domains, sort, base))
}

fn variables(parameters: usize, prior: usize) -> Vec<Term> {
    (prior..prior + parameters).rev().map(Term::Var).collect()
}

fn levels(signature: &Signature) -> Vec<u32> {
    vec![0; signature.params.len()]
}

struct Checked {
    block: Block,
    children: Vec<NameId>,
    mask: u8,
}

struct Search<'a> {
    terms: Terms<'a>,
    declarations: &'a Declarations,
}

impl Search<'_> {
    fn fields(
        &self,
        family: &Signature,
        parameters: &[ExprId],
        constructor: ExprId,
    ) -> Check<(Vec<ExprId>, ExprId)> {
        let (mut domains, result) = self.terms.telescope(constructor, false)?;
        let prefix = domains
            .get(..parameters.len())
            .ok_or(Invalid("missing inductive parameters"))?;
        let mut checker = Checker::new(self.terms.arena, self.declarations, &family.params)?;
        checker.push_telescope(prefix, parameters)?;
        Ok((domains.split_off(parameters.len()), result))
    }

    fn block(&self, signature: &Signature, base: LevelId) -> Check<Checked> {
        let name = signature.name;
        let info = signature.inductive.as_deref().ok_or(LIMIT)?;
        if info.family != name
            || info.num_indices != 0
            || info.num_motives != 1
            || !(1..=2).contains(&info.num_params)
            || info.constructors.len() > 8
            || signature.params.is_empty() && base != LevelId::ZERO
        {
            return Err(LIMIT);
        }
        let (params, _, local) = telescope(&self.terms, signature)?;
        let count = params.len();
        if count != info.num_params {
            return Err(LIMIT);
        }
        let mut declarations = vec![Decl {
            name: name.0,
            owner: None,
            body: Term::Sort(1),
        }];
        let mut children = Vec::new();
        let mut mask = u8::MAX;
        for ctor in &info.constructors {
            let checked = self.declarations.get(&ctor.name).ok_or(LIMIT)?;
            let (fields, result) = self.fields(signature, &params, checked.ty)?;
            if fields.len() != ctor.num_fields || fields.len() > 8 {
                return Err(LIMIT);
            }
            let mut uses = Vec::new();
            let mut residual = Vec::new();
            for (prior, domain) in fields.iter().copied().chain([result]).enumerate() {
                let term = match *self.terms.arena.get(domain) {
                    Expr::BVar(index)
                        if prior < fields.len() && (prior..prior + count).contains(&index) =>
                    {
                        Term::Var(index)
                    }
                    _ => {
                        let (head, args) = self.terms.spine(domain)?;
                        let Expr::Const {
                            name: target,
                            levels: us,
                        } = self.terms.arena.get(head)
                        else {
                            return Err(LIMIT);
                        };
                        let other = self.declarations.get(target).ok_or(LIMIT)?;
                        if args.len() != count
                            || us.len() != other.params.len()
                            || !(us.as_ref() == [local] || us.is_empty() && local == LevelId::ZERO)
                        {
                            return Err(LIMIT);
                        }
                        for (slot, &arg) in args.iter().enumerate() {
                            self.terms
                                .variable(arg, slot, count + prior)
                                .map_err(|_| LIMIT)?;
                        }
                        if *target != name {
                            if prior == fields.len() {
                                return Err(LIMIT);
                            }
                            children.push(*target);
                        }
                        Term::Call(Call {
                            head: Head::Original(target.0),
                            levels: levels(other),
                            args: variables(count, prior),
                        })
                    }
                };
                if prior < fields.len() {
                    uses.push(Use::Direct);
                }
                residual.push(term);
            }
            mask &= rules::eligibility(count, &uses).map_err(|_| LIMIT)?;
            let mut body = residual.pop().ok_or(LIMIT)?;
            for domain in residual.into_iter().rev() {
                body = Term::Pi(Box::new(domain), Box::new(body));
            }
            declarations.push(Decl {
                name: ctor.name.0,
                owner: Some(name.0),
                body,
            });
        }
        Ok(Checked {
            block: Block {
                parameters: count,
                levels: levels(signature),
                declarations,
            },
            children,
            mask,
        })
    }

    fn add(
        &self,
        instance: &mut Instance,
        name: NameId,
        uniform: Vec<Term>,
        checked: Checked,
    ) -> Check<()> {
        if let Some(old) = instance.containers.iter().find(|old| old.name == name) {
            return (old.uniform == uniform).then_some(()).ok_or(LIMIT);
        }
        if instance.containers.len() >= 8 || checked.block.parameters != uniform.len() {
            return Err(LIMIT);
        }
        instance.containers.push(Container {
            name,
            block: checked.block,
            uniform: uniform.clone(),
        });
        for child in checked.children {
            let signature = self.declarations.get(&child).ok_or(LIMIT)?;
            self.add(
                instance,
                child,
                uniform.clone(),
                self.block(signature, instance.base)?,
            )?;
        }
        Ok(())
    }

    fn occurrence(&self, instance: &mut Instance, body: ExprId, prior: usize) -> Check<()> {
        let (head, args) = self.terms.spine(body)?;
        let arena = self.terms.arena;
        let Expr::Const { name, levels: us } = arena.get(head) else {
            return Err(LIMIT);
        };
        let origin = &instance.origin;
        if name.0 == origin.member {
            return Ok(());
        }
        let signature = self.declarations.get(name).ok_or(LIMIT)?;
        let checked = self.block(signature, instance.base)?;
        if us.len() != signature.params.len()
            || !us.iter().all(|&level| level == instance.base)
            || args.len() != checked.block.parameters
        {
            return Err(LIMIT);
        }
        let read = |id: usize| match arena.resolve(id as u32).map(|expr| arena.get(expr)) {
            Ok(Expr::Const { name, levels })
                if name.0 == origin.member
                    && levels.len() == origin.levels.len()
                    && levels.iter().all(|&level| level == instance.base) =>
            {
                Node::Family
            }
            Ok(Expr::BVar(index)) => Node::Variable(*index),
            Ok(Expr::App { function, argument }) => {
                Node::Application(function.index() as usize, argument.index() as usize)
            }
            _ => Node::Other,
        };
        let sort = Sort::Type(0);
        let container = rules::Instance {
            checked: true,
            mask: checked.mask,
            domain: sort,
            result: sort,
        };
        let parameters = origin.parameters.len();
        let ids = args
            .iter()
            .map(|id| id.index() as usize)
            .collect::<Vec<_>>();
        let selection =
            rules::occurrence(container, sort, parameters, prior, &ids, read).map_err(|_| LIMIT)?;
        let uniform = selection
            .arguments
            .into_iter()
            .flatten()
            .map(|field| match field {
                Field::Recursive => Term::Call(Call {
                    head: Head::Original(origin.member),
                    levels: origin.levels.clone(),
                    args: variables(parameters, 0),
                }),
                Field::Parameter(slot) => Term::Var(parameters - 1 - slot),
            })
            .collect();
        self.add(instance, *name, uniform, checked)
    }
}

pub(super) fn collect(
    input: &Inductive,
    family: &InductiveType,
    decoder: &Decoder<impl BufRead>,
    arena: &Arena,
    declarations: &Declarations,
) -> Check<Instance> {
    let search = Search {
        terms: Terms::new(arena),
        declarations,
    };
    let signature = family.decl.signature(decoder, arena)?;
    let member = signature.name;
    let overlay = Declarations::from([(member, signature)]);
    let signature = &overlay[&member];
    let (domains, sort, base) = telescope(&search.terms, signature)?;
    let origin = Origin {
        member: member.0,
        parameters: vec![Term::Sort(1); domains.len()],
        levels: levels(signature),
    };
    let mut instance = Instance {
        origin,
        sort,
        base,
        containers: Vec::new(),
    };
    for &raw in &family.ctors {
        let name = decoder.name(raw)?;
        let Object(ctor) = input
            .ctors
            .iter()
            .find(|Object(ctor)| decoder.name(ctor.decl.name) == Ok(name))
            .ok_or(MISMATCH)?;
        let (fields, _) = search.fields(signature, &domains, arena.resolve(ctor.decl.r#type)?)?;
        for (prior, domain) in fields.into_iter().enumerate() {
            if search.terms.mentions(domain, &overlay)? {
                let (arguments, body) = search.terms.telescope(domain, false)?;
                for argument in &arguments {
                    if search.terms.mentions(*argument, &overlay)? {
                        return Err(Invalid("negative recursive occurrence"));
                    }
                }
                search.occurrence(&mut instance, body, prior + arguments.len())?;
            }
        }
    }
    if instance.containers.is_empty() {
        return Err(LIMIT);
    }
    Ok(instance)
}

#[test]
fn a_checked_structure_can_still_be_negative_in_its_parameter() {
    let input = include_bytes!("../../../../../tests/fixtures/structures.ndjson");
    let mut decoder = Decoder::new(input.as_slice());
    let mut arena = Arena::default();
    let mut declarations = Declarations::new();
    while !declarations.contains_key(&NameId(11)) {
        if let crate::export::Record::Structure(group) = decoder
            .next_record(&mut arena, &declarations)
            .unwrap()
            .unwrap()
        {
            group.publish(&mut declarations).unwrap();
        }
    }
    let search = Search {
        terms: Terms::new(&arena),
        declarations: &declarations,
    };
    let parcel = &declarations[&NameId(1)];
    let combine = &declarations[&NameId(11)];
    assert!(search.block(parcel, LevelId::ZERO).is_ok());
    assert_eq!(search.block(combine, LevelId::ZERO).err(), Some(LIMIT));
}
