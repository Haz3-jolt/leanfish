use super::super::structure::CheckedGroup;
use super::super::{
    Arena, Component, Constructor, Decoder, Expr, ExprId, Inductive, InductiveType, Level, LevelId,
    NameId, Object, Recursor,
};
use super::schema::Terms;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::kernel::product::Checker;
use crate::term::{
    ConstructorInfo, EnumerationRecursor, InductiveInfo, Recursor as Adapter, Signature,
    StructureRecursor,
};
use std::collections::HashMap;
use std::io::BufRead;

pub(super) type Check<T> = Result<T, CheckError>;

pub(super) struct Occurrence {
    pub field: usize,
    pub family: usize,
    pub arguments: Vec<ExprId>,
    pub indices: Vec<ExprId>,
}

pub(super) struct Branch {
    pub signature: Signature,
    pub fields: Vec<ExprId>,
    pub recursive: Vec<Occurrence>,
    pub indices: Vec<ExprId>,
    pub rhs: Option<ExprId>,
}

pub(super) struct Family {
    pub name: NameId,
    pub indices: Vec<ExprId>,
    pub rec: Signature,
    pub branches: Vec<Branch>,
}

pub(super) struct Group {
    pub parameters: Vec<ExprId>,
    pub levels: Vec<NameId>,
    pub target: Option<NameId>,
    pub families: Vec<Family>,
}

struct Formation<'a> {
    terms: Terms<'a>,
    declarations: &'a Declarations,
    overlay: Declarations,
    result: LevelId,
    group: Group,
}

fn permits_large(
    positive: bool,
    impredicative: bool,
    families: usize,
    constructors: usize,
    k_like: bool,
    eta: bool,
) -> bool {
    !impredicative
        && (positive
            || families == 1 && (constructors == 0 || constructors == 1 && (k_like || eta)))
}

#[cfg(kani)]
#[kani::proof]
fn elimination_permissions() {
    let positive: bool = kani::any();
    let impredicative: bool = kani::any();
    let families: usize = kani::any();
    let constructors: usize = kani::any();
    let k_like: bool = kani::any();
    let eta: bool = kani::any();
    let allowed = permits_large(positive, impredicative, families, constructors, k_like, eta);
    if impredicative {
        assert!(!allowed);
    } else if positive {
        assert!(allowed);
    } else if families != 1 || constructors > 1 {
        assert!(!allowed);
    } else if constructors == 0 {
        assert!(allowed);
    } else {
        assert_eq!(allowed, k_like || eta);
    }
    kani::cover!(!positive && allowed && constructors == 1 && k_like && !eta);
    kani::cover!(!positive && !allowed && families == 2 && constructors == 0 && !impredicative);
}

impl Formation<'_> {
    fn application(&self, expr: ExprId, prior: usize) -> Check<(usize, Vec<ExprId>)> {
        let (head, mut args) = self.terms.spine(expr)?;
        let Expr::Const { name, levels } = self.terms.arena.get(head) else {
            return Err(Invalid("expected inductive family"));
        };
        let family = self
            .group
            .families
            .iter()
            .position(|owner| owner.name == *name)
            .ok_or(Invalid("foreign inductive family"))?;
        self.terms.levels(levels, &self.group.levels)?;
        let params = self.group.parameters.len();
        if args.len() != params + self.group.families[family].indices.len() {
            return Err(Invalid("family application arity"));
        }
        for (slot, &arg) in args[..params].iter().enumerate() {
            self.terms.variable(arg, slot, params + prior)?;
        }
        let indices = args.split_off(params);
        for &index in &indices {
            if self.terms.mentions(index, &self.overlay)? {
                return Err(Invalid("recursive family in index"));
            }
        }
        Ok((family, indices))
    }

    fn constructor(
        &self,
        owner: usize,
        signature: Signature,
        rhs: Option<ExprId>,
        impredicative: bool,
    ) -> Check<Branch> {
        let arena = self.terms.arena;
        let (domains, output) = self.terms.telescope(signature.ty, false)?;
        let fields = self.terms.uniform(&self.group.parameters, domains)?;
        let mut checker = Checker::new(arena, self.declarations, &self.group.levels)?;
        checker.families = Some(&self.overlay);
        let universe = checker.scope.sort(self.result)?;
        for &domain in &self.group.parameters {
            checker.push_type(domain)?;
        }
        let mut recursive = Vec::new();
        for (field, &domain) in fields.iter().enumerate() {
            if self.terms.mentions(domain, &self.overlay)? {
                let (arguments, body) = self.terms.telescope(domain, false)?;
                for &argument in &arguments {
                    if self.terms.mentions(argument, &self.overlay)? {
                        return Err(Invalid("negative recursive occurrence"));
                    }
                }
                let (head, _) = self.terms.spine(body)?;
                if !matches!(arena.get(head), Expr::Const{name,..} if self.overlay.contains_key(name))
                {
                    return Err(Unsupported("nested recursive occurrence"));
                }
                let (family, indices) = self.application(body, field + arguments.len())?;
                recursive.push(Occurrence {
                    field,
                    family,
                    arguments,
                    indices,
                });
            }
            let sort = checker.push_type(domain)?;
            if !impredicative && !checker.scope.leq(sort, universe)? {
                return Err(Invalid("constructor field universe"));
            }
        }
        let (actual, indices) = self.application(output, fields.len())?;
        if actual != owner || checker.ensure_sort(output)? != universe {
            return Err(Invalid("constructor result"));
        }
        Ok(Branch {
            signature,
            fields,
            recursive,
            indices,
            rhs,
        })
    }

    fn flags(&self, index: usize, ty: &InductiveType, rec: &Recursor) -> Check<()> {
        let family = &self.group.families[index];
        let mut checker = Checker::new(self.terms.arena, self.declarations, &self.group.levels)?;
        let sort = checker.scope.sort(self.result)?;
        let one = checker.scope.sort_type(LevelId::ZERO)?;
        let positive = checker.scope.leq(one, sort)?;
        let singleton = self.group.families.len() == 1 && family.branches.len() == 1;
        let recursive = self
            .group
            .families
            .iter()
            .flat_map(|owner| &owner.branches)
            .any(|branch| !branch.recursive.is_empty());
        let projections =
            family.branches.len() == 1 && family.indices.is_empty() && !ty.is_impredicative;
        let eta = singleton && projections && !recursive;
        let k =
            singleton && sort == 0 && family.branches[0].fields.is_empty() && !ty.is_impredicative;
        if ty.is_rec != recursive {
            return Err(Unsupported("inconsistent recursion flag"));
        }
        if ty.is_impredicative && sort != 0
            || ty.has_projections && !projections
            || ty.has_eta && !eta
            || ty.is_k && !k
            || rec.k != ty.is_k
        {
            return Err(Invalid("inductive flags"));
        }
        if ty.has_eta && !ty.has_projections {
            return Err(Invalid("eta requires projections"));
        }
        if ty.has_large_elim
            && !permits_large(
                positive,
                ty.is_impredicative,
                self.group.families.len(),
                family.branches.len(),
                ty.is_k,
                ty.has_eta,
            )
        {
            return Err(Invalid("forbidden large elimination"));
        }
        Ok(())
    }
}

impl Inductive {
    pub(in crate::export) fn check_semantics(
        self,
        decoder: &Decoder<impl BufRead>,
        arena: &Arena,
        declarations: &Declarations,
    ) -> Check<CheckedGroup> {
        let terms = Terms::new(arena);
        let first = &self.types[0].0;
        let first_signature = first.decl.signature(decoder, arena)?;
        let (mut parameters, end) = terms.telescope(first_signature.ty, false)?;
        parameters.truncate(first.num_params as usize);
        let Expr::Sort(result) = *arena.get(end) else {
            return Err(Unsupported("inductive result requires reduction"));
        };
        let mut group = Group {
            parameters,
            levels: first_signature.params,
            target: None,
            families: Vec::new(),
        };
        let mut overlay = Declarations::new();
        let mut recs = HashMap::new();
        let mut ctors = HashMap::new();
        for Object(rec) in &self.recs {
            recs.insert(decoder.name(rec.decl.name)?, rec);
        }
        for Object(ctor) in &self.ctors {
            ctors.insert(decoder.name(ctor.decl.name)?, ctor);
        }
        let mut owners = Vec::new();
        for Object(ty) in &self.types {
            let signature = ty.decl.signature(decoder, arena)?;
            let name = signature.name;
            let rec_name = decoder
                .canonical
                .get(&(name, Component::Str("rec".into())))
                .ok_or(Invalid("missing recursor"))?;
            let rec = recs.remove(rec_name).ok_or(Invalid("missing recursor"))?;
            if ty.is_unsafe || rec.is_unsafe {
                return Err(Unsupported("unsafe inductive"));
            }
            if declarations.contains_key(&name) || declarations.contains_key(rec_name) {
                return Err(Invalid("duplicate declaration name"));
            }
            if ty.has_large_elim != first.has_large_elim
                || ty.is_impredicative != first.is_impredicative
            {
                return Err(Invalid("mixed mutual elimination"));
            }
            let (domains, end) = terms.telescope(signature.ty, false)?;
            let indices = terms.uniform(&group.parameters, domains)?;
            if arena.get(end) != &Expr::Sort(result) {
                return Err(Unsupported("mixed mutual universes"));
            }
            Checker::new(arena, declarations, &group.levels)?.ensure_sort(signature.ty)?;
            let rec_sig = rec.decl.signature(decoder, arena)?;
            group.target =
                decoder.recursor_target(&group.levels, &rec_sig.params, ty.has_large_elim)?;
            group.families.push(Family {
                name,
                indices,
                rec: rec_sig,
                branches: Vec::new(),
            });
            owners.push((ty, rec));
            overlay.insert(name, signature);
        }
        let mut formation = Formation {
            terms,
            declarations,
            overlay,
            result,
            group,
        };
        for (index, &(ty, rec)) in owners.iter().enumerate() {
            if rec.rules.len() != if ty.has_large_elim { ty.ctors.len() } else { 0 } {
                return Err(Invalid("incorrect computation rule count"));
            }
            for (tag, &raw) in ty.ctors.iter().enumerate() {
                let name = decoder.name(raw)?;
                let ctor = ctors[&name];
                if ctor.is_unsafe {
                    return Err(Unsupported("unsafe constructor"));
                }
                if declarations.contains_key(&name) {
                    return Err(Invalid("duplicate declaration name"));
                }
                let rhs = match rec.rules.get(tag) {
                    Some(Object(rule)) if decoder.name(rule.ctor)? == name => {
                        Some(arena.resolve(rule.rhs)?)
                    }
                    Some(_) => return Err(Invalid("recursor rule order")),
                    None => None,
                };
                let branch = formation.constructor(
                    index,
                    ctor.decl.signature(decoder, arena)?,
                    rhs,
                    ty.is_impredicative,
                )?;
                formation.group.families[index].branches.push(branch);
            }
        }
        for (index, &(ty, rec)) in owners.iter().enumerate() {
            formation.flags(index, ty, rec)?;
        }
        let annotations = ["outParam", "semiOutParam"].map(|name| {
            decoder
                .canonical
                .get(&(NameId(0), Component::Str(name.into())))
        });
        for domain in &mut formation.group.parameters {
            while let Expr::App { function, argument } = *arena.get(*domain)
                && let Expr::Const { name, .. } = arena.get(function)
                && annotations.contains(&Some(name))
            {
                if !declarations
                    .get(name)
                    .is_some_and(|decl| decl.is_sort_identity(arena))
                {
                    return Err(Unsupported("unchecked parameter annotation"));
                }
                *domain = argument;
            }
        }
        formation.terms.eliminators(&formation.group)?;
        let mut members = Vec::new();
        for (mut family, (ty, rec)) in formation.group.families.into_iter().zip(owners) {
            let mut signature = formation
                .overlay
                .remove(&family.name)
                .ok_or(Invalid("missing family"))?;
            let metadata = Box::new(InductiveInfo {
                family: family.name,
                num_params: formation.group.parameters.len(),
                num_indices: family.indices.len(),
                num_motives: self.types.len(),
                num_minors: self.ctors.len(),
                has_projections: ty.has_projections,
                has_eta: ty.has_eta,
                k: ty.is_k,
                constructors: family
                    .branches
                    .iter()
                    .map(|branch| ConstructorInfo {
                        name: branch.signature.name,
                        num_fields: branch.fields.len(),
                        rhs: branch.rhs,
                    })
                    .collect(),
            });
            family.rec.recursor = Some(adapter(
                arena, decoder, &family, &signature, ty, rec, &ctors,
            ));
            signature.inductive = Some(metadata.clone());
            family.rec.inductive = Some(metadata);
            members.push(signature);
            members.extend(family.branches.into_iter().map(|branch| branch.signature));
            members.push(family.rec);
        }
        Ok(CheckedGroup(members))
    }
}

fn adapter(
    arena: &Arena,
    decoder: &Decoder<impl BufRead>,
    family: &Family,
    signature: &Signature,
    ty: &InductiveType,
    rec: &Recursor,
    ctors: &HashMap<NameId, &Constructor>,
) -> Adapter {
    if rec.num_motives != 1 || ty.is_rec {
        return Adapter::Direct;
    }
    if ty.num_params == 0
        && ty.num_indices == 0
        && signature.params.is_empty()
        && family
            .branches
            .iter()
            .all(|branch| branch.fields.is_empty())
    {
        return Adapter::Enumeration(EnumerationRecursor {
            family: family.name,
            constructors: family
                .branches
                .iter()
                .map(|branch| branch.signature.name)
                .collect(),
        });
    }
    if let [branch] = family.branches.as_slice() {
        let constructor = branch.signature.name;
        if ty.is_k
            && let Ok(adapter) = ty.indexed_adapter(ctors[&constructor], rec, decoder, arena)
        {
            return adapter;
        }
        if ty.num_params == 1
            && ty.num_indices == 0
            && ty.has_large_elim
            && signature.params.len() <= 1
            && let Expr::Pi { domain, body } = *arena.get(signature.ty)
            && arena.get(domain) == arena.get(body)
            && let Expr::Sort(level) = *arena.get(domain)
            && let Some(Level::Succ(base)) = arena.levels.get(level)
            && (signature.params.is_empty() && base == LevelId::ZERO
                || matches!(arena.levels.get(base),Some(Level::Param(name)) if signature.params==[name]))
            && let [field] = branch.fields.as_slice()
        {
            let mut field = *field;
            let mut arity = 0;
            while let Expr::Pi { domain, body } = *arena.get(field) {
                if arena.get(domain) != &Expr::BVar(arity) {
                    return Adapter::Direct;
                }
                arity += 1;
                field = body;
            }
            if arena.get(field) == &Expr::BVar(arity) {
                return Adapter::Structure(StructureRecursor {
                    family: family.name,
                    constructor,
                    field_arity: arity,
                });
            }
        }
    }
    Adapter::Direct
}
