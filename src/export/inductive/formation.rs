use super::super::structure::CheckedGroup;
use super::super::{
    Arena, Component, Constructor, Decoder, Expr, ExprId, Inductive, InductiveType, Level, LevelId,
    NameId, Object, Recursor,
};
use super::schema::Terms;
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::kernel::product::{Checker, binding};
use crate::term::{
    ConstructorInfo, EnumerationRecursor, InductiveInfo, Recursor as Adapter, Signature,
    StructureRecursor,
};
use std::collections::HashMap;
use std::io::BufRead;

pub(super) type Check<T> = Result<T, CheckError>;

pub(super) fn field_universe(
    impredicative: bool,
    sort: usize,
    universe: usize,
    leq: impl FnOnce(usize, usize) -> Check<bool>,
) -> Check<()> {
    if impredicative || leq(sort, universe)? {
        Ok(())
    } else {
        Err(Invalid("constructor field universe"))
    }
}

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

struct Elimination {
    prop: bool,
    positive: bool,
    families: usize,
    constructors: usize,
    indexed: bool,
    recursive: bool,
    fieldless: bool,
}

impl Elimination {
    fn check(
        &self,
        impredicative: bool,
        projections: bool,
        eta: bool,
        is_k: bool,
        rec_k: bool,
        large: bool,
    ) -> Check<()> {
        let singleton = self.families == 1 && self.constructors == 1;
        if impredicative && !self.prop
            || projections && (self.constructors != 1 || self.indexed || impredicative)
            || eta && (!singleton || self.recursive)
            || is_k && !(singleton && self.prop && self.fieldless)
            || rec_k != is_k
        {
            return Err(Invalid("inductive flags"));
        }
        if eta && !projections {
            return Err(Invalid("eta requires projections"));
        }
        if large
            && !permits_large(
                self.positive,
                impredicative,
                self.families,
                self.constructors,
                is_k,
                eta,
            )
        {
            return Err(Invalid("forbidden large elimination"));
        }
        Ok(())
    }
}

#[cfg(kani)]
#[kani::proof]
fn singleton_elimination() {
    let [prop, positive] = kani::any::<[bool; 2]>();
    kani::assume(!(prop && positive));
    let [imp, projections, eta, owner, rec, large] = kani::any::<[bool; 6]>();
    let shape = Elimination {
        prop,
        positive,
        families: 1,
        constructors: 1,
        indexed: false,
        recursive: false,
        fieldless: true,
    };
    let allowed = shape
        .check(imp, projections, eta, owner, rec, large)
        .is_ok();
    let k_like = prop && owner && rec;
    let ordinary = !owner && !rec && (!large || positive || eta);
    let restricted = imp && (large || projections || !prop);
    assert_eq!(
        allowed,
        !restricted && (!eta || projections) && (k_like || ordinary)
    );
    kani::cover!(allowed && rec && large && !eta);
    kani::cover!(allowed && imp && rec && !large);
    kani::cover!(allowed && large && !positive && !prop);
    kani::cover!(!allowed && owner && rec && !positive && !prop);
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

fn selected_argument(arena: &Arena, mut body: ExprId, args: &[ExprId]) -> Option<ExprId> {
    for _ in args {
        let Expr::Lam { body: next, .. } = *arena.get(body) else {
            return None;
        };
        body = next;
    }
    let Expr::BVar(index) = *arena.get(body) else {
        return None;
    };
    Some(binding(args, index).ok()?.0)
}

fn is_opt_param(arena: &Arena, definition: &Signature) -> bool {
    if let Expr::Pi { domain, body } = *arena.get(definition.ty)
        && let Expr::Sort(level) = *arena.get(domain)
        && let Some(Level::Param(param)) = arena.levels.get(level)
        && definition.params == [param]
        && let Expr::Pi {
            domain: default,
            body: result,
        } = *arena.get(body)
        && arena.get(default) == &Expr::BVar(0)
        && arena.get(result) == arena.get(domain)
        && let Some(value) = definition.body
        && let Expr::Lam { body, .. } = *arena.get(value)
        && let Expr::Lam { body, .. } = *arena.get(body)
    {
        arena.get(body) == &Expr::BVar(1)
    } else {
        false
    }
}

fn eliminator_field(
    arena: &Arena,
    mut field: ExprId,
    opt_param: Option<(NameId, bool)>,
) -> Check<ExprId> {
    while let Some((root, checked)) = opt_param
        && let Expr::App { function, .. } = *arena.get(field)
        && let Expr::App { function, argument } = *arena.get(function)
        && let Expr::Const { name, levels } = arena.get(function)
        && *name == root
    {
        if !checked || levels.len() != 1 {
            return Err(Unsupported("unchecked optional field annotation"));
        }
        field = argument;
    }
    Ok(field)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(9)]
fn optional_field_annotation() {
    use crate::term::model_expr_id as id;

    let [root, name, param, declared] = kani::any::<[NameId; 4]>();
    let [default_type, selected, field_index, default_index] = kani::any::<[usize; 4]>();
    let [has_body, same_sort, has_level] = kani::any::<[bool; 3]>();
    let mut levels = crate::level::Levels::default();
    kani::assume(param != NameId(0));
    let level = levels.push(1, Level::Param(param)).unwrap();
    let application = |function, argument| Expr::App {
        function: id(function),
        argument: id(argument),
    };
    let mut arena = Arena::model(vec![
        Expr::Sort(level),
        Expr::BVar(default_type),
        Expr::Sort(if same_sort { level } else { LevelId::ZERO }),
        Expr::Pi {
            domain: id(1),
            body: id(2),
        },
        Expr::Pi {
            domain: id(0),
            body: id(3),
        },
        Expr::BVar(selected),
        Expr::Lam {
            domain: id(1),
            body: id(5),
        },
        Expr::Lam {
            domain: id(0),
            body: id(6),
        },
    ]);
    arena.levels = levels;
    let signature = Signature {
        name: root,
        params: vec![declared],
        ty: id(4),
        body: has_body.then_some(id(7)),
        inductive: None,
        recursor: None,
    };
    let checked = is_opt_param(&arena, &signature);
    let authentic =
        param == declared && same_sort && default_type == 0 && has_body && selected == 1;
    assert_eq!(checked, authentic);
    let fields = Arena::model(vec![
        Expr::BVar(field_index),
        Expr::BVar(default_index),
        Expr::Const {
            name,
            levels: if has_level {
                Box::new([LevelId::ZERO])
            } else {
                Box::new([])
            },
        },
        application(2, 0),
        application(3, 1),
        application(2, 4),
        application(5, 1),
    ]);
    let verify = |field| {
        let result = eliminator_field(&fields, field, Some((root, checked)));
        if name != root || field == id(3) {
            assert_eq!(result, Ok(field));
        } else if authentic && has_level {
            assert_eq!(result, Ok(id(0)));
        } else {
            assert!(matches!(result, Err(Unsupported(_))));
        }
    };
    verify(id(3));
    verify(id(4));
    verify(id(6));
    kani::cover!(name == root && authentic && has_level && field_index != default_index);
    kani::cover!(name == root && !authentic && has_level && selected == 1);
    kani::cover!(name != root && authentic && has_level);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn saturated_selector() {
    use crate::term::model_expr_id as id;

    let index: usize = kani::any();
    let variable: bool = kani::any();
    let arity: usize = kani::any();
    let supplied: usize = kani::any();
    kani::assume(arity <= 3 && supplied <= 3);
    let lambda = |body| Expr::Lam {
        domain: id(0),
        body: id(body),
    };
    let arena = Arena::model(vec![
        Expr::Sort(LevelId::ZERO),
        if variable {
            Expr::BVar(index)
        } else {
            Expr::Sort(LevelId::ZERO)
        },
        lambda(1),
        lambda(2),
        lambda(3),
    ]);
    let args = [id(0), id(1), id(2)];
    let actual = selected_argument(&arena, id(1 + arity as u32), &args[..supplied]);
    let expected = match (arity, index) {
        (1, 0) | (2, 1) | (3, 2) => Some(id(0)),
        (2, 0) | (3, 1) => Some(id(1)),
        (3, 0) => Some(id(2)),
        _ => None,
    };
    assert_eq!(
        actual,
        if variable && supplied == arity {
            expected
        } else {
            None
        }
    );
    kani::cover!(arity == 2 && actual == Some(id(0)));
    kani::cover!(arity == 2 && actual == Some(id(1)));
    kani::cover!(supplied < arity && actual.is_none());
    kani::cover!(supplied > arity && actual.is_none());
}

impl Formation<'_> {
    fn recursive_target(&self, body: ExprId) -> Check<ExprId> {
        const NESTED: CheckError = Unsupported("nested recursive occurrence");
        let (head, args) = self.terms.spine(body)?;
        let Expr::Const { name, levels } = self.terms.arena.get(head) else {
            return Err(NESTED);
        };
        if self.overlay.contains_key(name) {
            return Ok(body);
        }
        let definition = self.declarations.get(name).ok_or(NESTED)?;
        if levels.len() != definition.params.len() {
            return Err(NESTED);
        }
        let target = selected_argument(self.terms.arena, definition.body.ok_or(NESTED)?, &args)
            .ok_or(NESTED)?;
        for argument in args {
            if argument != target && self.terms.mentions(argument, &self.overlay)? {
                return Err(NESTED);
            }
        }
        let (head, _) = self.terms.spine(target)?;
        match self.terms.arena.get(head) {
            Expr::Const { name, .. } if self.overlay.contains_key(name) => Ok(target),
            _ => Err(NESTED),
        }
    }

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
        let (mut domains, output) = self.terms.telescope(signature.ty, false)?;
        let mut checker = Checker::new(arena, self.declarations, &self.group.levels)?;
        let parameters = &self.group.parameters;
        let prefix = domains
            .get(..parameters.len())
            .ok_or(Invalid("missing inductive parameters"))?;
        checker.push_telescope(prefix, parameters)?;
        let fields = domains.split_off(parameters.len());
        checker.families = Some(&self.overlay);
        let universe = checker.scope.sort(self.result)?;
        let mut recursive = Vec::new();
        for (field, &domain) in fields.iter().enumerate() {
            if self.terms.mentions(domain, &self.overlay)? {
                let (arguments, body) = self.terms.telescope(domain, false)?;
                for &argument in &arguments {
                    if self.terms.mentions(argument, &self.overlay)? {
                        return Err(Invalid("negative recursive occurrence"));
                    }
                }
                let target = self.recursive_target(body)?;
                let (family, indices) = self.application(target, field + arguments.len())?;
                recursive.push(Occurrence {
                    field,
                    family,
                    arguments,
                    indices,
                });
            }
            let sort = checker.push_type(domain)?;
            field_universe(impredicative, sort, universe, |lower, upper| {
                checker.scope.leq(lower, upper)
            })?;
        }
        let (actual, indices) = self.application(output, fields.len())?;
        if actual != owner {
            return Err(Invalid("constructor result"));
        }
        checker.check_indices(
            &self.group.families[owner].indices,
            &indices,
            fields.len(),
            universe,
        )?;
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
        let recursive = self
            .group
            .families
            .iter()
            .flat_map(|owner| &owner.branches)
            .any(|branch| !branch.recursive.is_empty());
        if ty.is_rec != recursive {
            return Err(Unsupported("inconsistent recursion flag"));
        }
        Elimination {
            prop: sort == 0,
            positive,
            families: self.group.families.len(),
            constructors: family.branches.len(),
            indexed: !family.indices.is_empty(),
            recursive,
            fieldless: matches!(family.branches.as_slice(), [branch] if branch.fields.is_empty()),
        }
        .check(
            ty.is_impredicative,
            ty.has_projections,
            ty.has_eta,
            ty.is_k,
            rec.k,
            ty.has_large_elim,
        )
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
        let (domains, end) = terms.telescope(first_signature.ty, false)?;
        let parameters = domains
            .get(..first.num_params as usize)
            .ok_or(Invalid("missing inductive parameters"))?
            .to_vec();
        let mut first_telescope = Some((domains, end));
        let result = match arena.get(end) {
            Expr::Sort(level) => *level,
            expr if super::needs_reduction(expr) => {
                return Err(Unsupported("inductive result requires reduction"));
            }
            _ => return Err(Invalid("inductive result must be a sort")),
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
            let (mut domains, end) = match first_telescope.take() {
                Some(telescope) => telescope,
                None => terms.telescope(signature.ty, false)?,
            };
            let Expr::Sort(level) = *arena.get(end) else {
                return Err(Unsupported("mixed mutual universes"));
            };
            terms
                .same_level(result, level)
                .map_err(|error| match error {
                    Invalid(_) => Unsupported("mixed mutual universes"),
                    _ => error,
                })?;
            let mut checker = Checker::new(arena, declarations, &group.levels)?;
            checker.push_telescope(&domains, &group.parameters)?;
            checker.ensure_sort(end)?;
            let indices = domains.split_off(group.parameters.len());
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
        let opt_param = decoder
            .canonical
            .get(&(NameId(0), Component::Str("optParam".into())))
            .map(|name| {
                (
                    *name,
                    declarations
                        .get(name)
                        .is_some_and(|decl| is_opt_param(arena, decl)),
                )
            });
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
                let mut branch = formation.constructor(
                    index,
                    ctor.decl.signature(decoder, arena)?,
                    rhs,
                    ty.is_impredicative,
                )?;
                for field in &mut branch.fields {
                    *field = eliminator_field(arena, *field, opt_param)?;
                }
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
                if declarations
                    .get(name)
                    .and_then(|decl| decl.sort_identity_domain(arena))
                    .is_none()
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
            family.rec.recursor = adapter(arena, decoder, &family, &signature, ty, rec, &ctors);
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
) -> Option<Adapter> {
    if rec.num_motives != 1 || ty.is_rec {
        return Some(Adapter::Direct);
    }
    if ty.num_params == 0
        && ty.num_indices == 0
        && family
            .branches
            .iter()
            .all(|branch| branch.fields.is_empty())
    {
        if family.branches.len() == 1 {
            return None;
        }
        if !signature.params.is_empty() {
            return Some(Adapter::Direct);
        }
        return Some(Adapter::Enumeration(Box::new(EnumerationRecursor {
            family: family.name,
            constructors: family
                .branches
                .iter()
                .map(|branch| branch.signature.name)
                .collect(),
        })));
    }
    if let [branch] = family.branches.as_slice() {
        let constructor = branch.signature.name;
        if ty.is_k
            && let Ok(adapter) = ty.indexed_adapter(ctors[&constructor], rec, decoder, arena)
        {
            return Some(adapter);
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
                    return Some(Adapter::Direct);
                }
                arity += 1;
                field = body;
            }
            if arena.get(field) == &Expr::BVar(arity) {
                return Some(Adapter::Structure(StructureRecursor {
                    family: family.name,
                    constructor,
                    field_arity: arity,
                }));
            }
        }
    }
    Some(Adapter::Direct)
}
