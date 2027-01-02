use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use crate::context::{BinderType, LocalContext, lookup};
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId, Recursor, Theorem};
use beta::{Budget, Inferred};

mod beta;
mod definition;
#[cfg(any(test, kani))]
pub(crate) mod delta;
mod enumeration;
#[cfg(any(test, kani))]
mod eta;
#[cfg(any(test, kani))]
mod nat_mul_div;
pub(crate) mod product;
#[cfg(any(test, kani))]
mod safety;
mod structure;

const PREFIX_LIMIT: usize = 1024;

enum PrefixStep {
    Hit,
    Append(BinderType),
    Fallback,
}

#[cfg(test)]
#[derive(Debug, Default)]
struct Statistics {
    lookups: usize,
    hits: usize,
    misses: usize,
    fallbacks: usize,
    borrowed_tails: usize,
}

pub(crate) struct PrefixCache {
    rows: LocalContext,
    limit: usize,
    #[cfg(test)]
    stats: Statistics,
}

impl Default for PrefixCache {
    fn default() -> Self {
        Self::new(PREFIX_LIMIT)
    }
}

impl PrefixCache {
    fn new(limit: usize) -> Self {
        Self {
            rows: Vec::with_capacity(limit),
            limit,
            #[cfg(test)]
            stats: Statistics::default(),
        }
    }

    #[cfg(test)]
    fn storage_bytes(&self) -> usize {
        size_of::<Self>() + self.rows.capacity() * size_of::<BinderType>()
    }

    fn step(
        rows: &[BinderType],
        limit: usize,
        parent: usize,
        expr: &Expr,
    ) -> Result<PrefixStep, CheckError> {
        let key = match *expr {
            Expr::Sort(LevelId::ZERO) => BinderType::Sort(0),
            Expr::BVar(index) => BinderType::Var(index),
            _ => return Ok(PrefixStep::Fallback),
        };
        if rows.get(parent) == Some(&key) {
            Ok(PrefixStep::Hit)
        } else if parent == rows.len() && parent < limit {
            check_simple_domain(rows, expr, |_| Ok(0)).map(PrefixStep::Append)
        } else {
            Ok(PrefixStep::Fallback)
        }
    }

    fn extend(&mut self, parent: usize, expr: &Expr) -> Result<bool, CheckError> {
        let step = Self::step(&self.rows, self.limit, parent, expr);
        #[cfg(test)]
        {
            let hit = matches!(step, Ok(PrefixStep::Hit));
            self.stats.lookups += 1;
            self.stats.hits += usize::from(hit);
            self.stats.misses += usize::from(!hit);
            self.stats.fallbacks += usize::from(matches!(step, Ok(PrefixStep::Fallback)));
        }
        match step? {
            PrefixStep::Hit => (),
            PrefixStep::Append(entry) => self.rows.push(entry),
            PrefixStep::Fallback => return Ok(false),
        }
        Ok(true)
    }

    fn replay(&self, prefix: usize) -> LocalContext {
        if prefix == 0 {
            return LocalContext::new();
        }
        let mut context = LocalContext::with_capacity(prefix + 1);
        context.extend_from_slice(&self.rows[..prefix]);
        context
    }
}

pub(super) enum Judgment<'a> {
    Theorem(&'a mut PrefixCache),
    Definition,
}

struct Simple<'a> {
    declarations: &'a Declarations,
    budget: Budget,
    allows_scoped_products: bool,
    remaining: usize,
}

impl<'a> Simple<'a> {
    fn new(declarations: &'a Declarations, allows_scoped_products: bool) -> Self {
        Self {
            declarations,
            budget: Budget::new(),
            allows_scoped_products,
            remaining: product::VISITS,
        }
    }

    fn binder(
        &mut self,
        arena: &Arena,
        context: &mut LocalContext,
        domain: ExprId,
        scope: &mut Scope,
    ) -> Result<BinderType, CheckError> {
        if !self.allows_scoped_products && matches!(arena.get(domain), Expr::Pi { .. }) {
            return Err(product::DOMAIN);
        }
        check_domain(arena, context, domain, scope, self.declarations)
    }

    fn theorem_domain(
        &mut self,
        arena: &'a Arena,
        context: &mut LocalContext,
        domain: ExprId,
        scope: &mut Scope<'a>,
    ) -> Result<BinderType, CheckError> {
        if matches!(arena.get(domain), Expr::App { .. }) {
            infer::<false>(arena, domain, context, scope, self)?.as_type()
        } else {
            self.binder(arena, context, domain, scope)
        }
    }
}

pub(super) fn check_declaration(
    arena: &Arena,
    declaration: &Theorem,
    declarations: &Declarations,
    judgment: Judgment,
    allows_scoped_products: bool,
) -> Result<(), CheckError> {
    let mut simple = Simple::new(declarations, allows_scoped_products);
    let theorem = matches!(judgment, Judgment::Theorem(_));
    let result = match judgment {
        Judgment::Theorem(cache) => check_simple(arena, declaration, &mut simple, cache),
        Judgment::Definition => definition::check_definition(arena, declaration, &mut simple),
    };
    if allows_scoped_products && let Err(Unsupported(_)) = result {
        return product::check(arena, declaration, declarations, theorem);
    }
    result
}

fn check_simple<'a>(
    arena: &'a Arena,
    theorem: &Theorem,
    simple: &mut Simple<'a>,
    cache: &mut PrefixCache,
) -> Result<(), CheckError> {
    let mut ty = theorem.ty;
    let mut value = theorem.value;
    let mut prefix = 0;
    if theorem.params.is_empty() && cache.limit != 0 {
        while let (
            Expr::Pi { domain, body },
            Expr::Lam {
                domain: annotation,
                body: proof,
            },
        ) = (arena.get(ty), arena.get(value))
        {
            if domain != annotation || !cache.extend(prefix, arena.get(*domain))? {
                break;
            }
            prefix += 1;
            ty = *body;
            value = *proof;
        }
        if let (Expr::BVar(goal), Expr::BVar(proof)) = (arena.get(ty), arena.get(value)) {
            #[cfg(test)]
            {
                cache.stats.borrowed_tails += 1;
            }
            return check_variable_tail(&cache.rows[..prefix], *goal, *proof);
        }
    }
    let mut scope = Scope::new(&arena.levels, &theorem.params)?;
    let mut context = cache.replay(prefix);
    while let (
        Expr::Pi { domain, body },
        Expr::Lam {
            domain: annotation,
            body: proof,
        },
    ) = (arena.get(ty), arena.get(value))
    {
        if domain != annotation {
            break;
        }
        let binder = simple.theorem_domain(arena, &mut context, *domain, &mut scope)?;
        context.push(binder);
        ty = *body;
        value = *proof;
    }
    let expected = check_prop(arena, ty, &mut context, &mut scope, simple)?;
    if infer::<false>(arena, value, &mut context, &mut scope, simple)?.ty != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
}

fn type_universe(context: &[BinderType], index: usize) -> Result<usize, CheckError> {
    match lookup(context, index) {
        Some(BinderType::Sort(universe)) => Ok(universe),
        Some(_) => Err(Invalid("term used as a type")),
        None => Err(Invalid("unbound proposition variable")),
    }
}

fn check_goal(context: &[BinderType], index: usize) -> Result<BinderType, CheckError> {
    if type_universe(context, index)? != 0 {
        return Err(Invalid("expected a proposition"));
    }
    Ok(BinderType::Var(index))
}

fn infer_variable(context: &[BinderType], index: usize) -> Result<BinderType, CheckError> {
    lookup(context, index).ok_or(Invalid("unbound variable"))
}

fn check_variable_tail(
    context: &[BinderType],
    goal: usize,
    proof: usize,
) -> Result<(), CheckError> {
    let expected = check_goal(context, goal)?;
    if infer_variable(context, proof)? != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
}

#[cfg(test)]
thread_local! {
    static DOMAIN_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn check_simple_domain(
    context: &[BinderType],
    expr: &Expr,
    sort: impl FnOnce(LevelId) -> Result<usize, CheckError>,
) -> Result<BinderType, CheckError> {
    #[cfg(test)]
    DOMAIN_CHECKS.set(DOMAIN_CHECKS.get() + 1);
    match *expr {
        Expr::Sort(level) => Ok(BinderType::Sort(sort(level)?)),
        Expr::BVar(index) => {
            type_universe(context, index)?;
            Ok(BinderType::Var(index))
        }
        Expr::Pi { .. } => Err(product::DOMAIN),
        Expr::Const { .. } => Err(Unsupported("constant in a type")),
        Expr::App { .. } => Err(Unsupported("application in a type")),
        Expr::Let { .. } | Expr::Proj { .. } => Err(Unsupported("dependent domain")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
        Expr::Nat(_) => Err(Invalid("natural used as a type")),
        Expr::Text(_) => Err(Invalid("string used as a type")),
    }
}

// A rigid non-sort cannot become a sort through conversion. A definition,
// projection or recursor may still reduce, so leave those to shared inference.
fn type_head<'a>(
    arena: &'a Arena,
    ty: ExprId,
    scope: &mut Scope,
    declarations: &Declarations,
) -> Result<&'a Expr, CheckError> {
    let expr = arena.get(ty);
    let Expr::Const { name, levels } = expr else {
        return Ok(expr);
    };
    let decl = declarations.get(name).ok_or(Invalid("unknown constant"))?;
    scope.with_arguments(&decl.params, levels, |_| {
        let mut head = arena.get(decl.ty);
        while let Expr::App { function, .. } = head {
            head = arena.get(*function);
        }
        match head {
            Expr::Pi { .. } => Err(Invalid("expected a type")),
            Expr::Const { name, .. }
                if declarations
                    .get(name)
                    .is_some_and(|d| d.body.is_none() && d.recursor_info().is_none()) =>
            {
                Err(Invalid("expected a type"))
            }
            _ => Ok(expr),
        }
    })
}

fn check_domain(
    arena: &Arena,
    context: &mut LocalContext,
    expr: ExprId,
    scope: &mut Scope,
    declarations: &Declarations,
) -> Result<BinderType, CheckError> {
    let expr = type_head(arena, expr, scope, declarations)?;
    let Expr::Pi { domain, body } = *expr else {
        return check_simple_domain(context, expr, |id| scope.sort(id));
    };
    #[cfg(test)]
    DOMAIN_CHECKS.set(DOMAIN_CHECKS.get() + 1);
    let (&Expr::BVar(from), &Expr::BVar(to)) = (arena.get(domain), arena.get(body)) else {
        return Err(product::DOMAIN);
    };
    if type_universe(context, from)? != 0 {
        return Err(product::DOMAIN);
    }
    context.push(BinderType::Var(from));
    let universe = type_universe(context, to);
    context.pop();
    if universe? != 0 {
        return Err(product::DOMAIN);
    }
    Ok(BinderType::Arrow(
        from,
        to.checked_sub(1).ok_or(Invalid("dependent proof"))?,
    ))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(9)]
fn prefix_reuse_matches_validation() {
    fn domain() -> Expr {
        if kani::any() {
            Expr::Sort(LevelId::ZERO)
        } else {
            Expr::BVar(kani::any())
        }
    }

    fn zero_sort(id: LevelId) -> Result<usize, CheckError> {
        assert_eq!(id, LevelId::ZERO);
        Ok(0)
    }

    let mut rows: [BinderType; 8] = kani::any();
    let parent: usize = kani::any();
    let depth: usize = kani::any();
    kani::assume(parent < depth && depth <= rows.len());
    let original = domain();
    let inserted = PrefixCache::step(&rows[..parent], rows.len(), parent, &original);
    let Ok(stored) = check_simple_domain(&rows[..parent], &original, zero_sort) else {
        kani::cover!(true);
        assert!(inserted.is_err());
        return;
    };
    assert!(matches!(inserted, Ok(PrefixStep::Append(entry)) if entry == stored));
    rows[parent] = stored;

    let expr = domain();
    let probe = PrefixCache::step(&rows[..depth], rows.len(), parent, &expr);
    if check_simple_domain(&rows[..parent], &expr, zero_sort).ok() != Some(stored) {
        kani::cover!(true);
        assert!(matches!(probe, Ok(PrefixStep::Fallback)));
        return;
    }
    kani::cover!(stored == BinderType::Sort(0));
    kani::cover!(parent == 7 && stored == BinderType::Var(6));
    assert!(matches!(probe, Ok(PrefixStep::Hit)));
}

#[cfg(kani)]
#[kani::proof]
fn borrowed_tail_checks_both_variables() {
    let rows: [BinderType; 8] = kani::any();
    let depth: usize = kani::any();
    kani::assume(depth <= rows.len());
    let context = &rows[..depth];
    let goal: usize = kani::any();
    let proof: usize = kani::any();
    let proposition = lookup(context, goal) == Some(BinderType::Sort(0));
    let inferred = lookup(context, proof);
    let matches = inferred == Some(BinderType::Var(goal));
    kani::cover!(proposition && matches && depth == 8);
    kani::cover!(proposition && inferred.is_none());
    kani::cover!(proposition && inferred.is_some() && !matches);
    kani::cover!(!proposition && matches);
    assert_eq!(
        check_variable_tail(context, goal, proof).is_ok(),
        proposition && matches
    );
}

fn check_prop<'a>(
    arena: &'a Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope<'a>,
    simple: &mut Simple<'a>,
) -> Result<Vec<BinderType>, CheckError> {
    let prefix = context.len();
    let goal = loop {
        match *type_head(arena, ty, scope, simple.declarations)? {
            Expr::Pi { domain, body } => {
                let binder = simple.theorem_domain(arena, context, domain, scope)?;
                context.push(binder);
                ty = body;
            }
            Expr::BVar(index) => break check_goal(context, index)?,
            Expr::App { .. } => {
                let goal = infer::<false>(arena, ty, context, scope, simple)?;
                if goal.ty != [BinderType::Sort(0)] {
                    return Err(Invalid("expected a proposition"));
                }
                break goal.as_type()?;
            }
            Expr::Const { .. } | Expr::Let { .. } | Expr::Proj { .. } => {
                return Err(Unsupported("dependent proposition"));
            }
            _ => return Err(Invalid("expected a proposition")),
        }
    };
    context.push(goal);
    let mut expected = context.drain(prefix..).rev().collect();
    expand_result(&mut expected)?;
    Ok(expected)
}

fn expand_result(ty: &mut Vec<BinderType>) -> Result<(), CheckError> {
    if let BinderType::Arrow(from, to) = ty[0] {
        ty[0] = BinderType::Var(from);
        ty.insert(
            0,
            BinderType::Var(to.checked_add(1).ok_or(Invalid("index overflow"))?),
        );
    }
    Ok(())
}

enum Frame {
    Annotation(ExprId),
    Lambda(usize),
    Function {
        application: ExprId,
        argument: ExprId,
    },
    Argument(Inferred),
}

fn recursor_spine(stack: &[Frame], arity: usize) -> Option<(usize, ExprId)> {
    let start = stack.len().checked_sub(arity)?;
    let (Frame::Function { application, .. }, rest) = stack[start..].split_first()? else {
        return None;
    };
    rest.iter()
        .all(|frame| matches!(frame, Frame::Function { .. }))
        .then_some((start, *application))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn saturated_spine() {
    let functions: [bool; 4] = kani::any();
    let frames: [Frame; 4] = std::array::from_fn(|i| {
        if functions[i] {
            Frame::Function {
                application: crate::term::model_expr_id(i as u32),
                argument: crate::term::model_expr_id(99),
            }
        } else {
            Frame::Lambda(0)
        }
    });
    let arity: usize = kani::any();
    let selected = recursor_spine(&frames, arity);
    let available = functions.iter().rev().take_while(|b| **b).count();
    assert_eq!(selected.is_some(), arity != 0 && arity <= available);
    if let Some((start, app)) = selected {
        assert_eq!(start + arity, 4);
        assert_eq!(app.index() as usize, start);
        kani::cover!(arity == 4);
    }
    kani::cover!(available == 2 && arity == 3);
}

// All references live in a single arena and a single universe substitution.
// Canonicalize common leaves and one layer of motive annotation. Opaque
// subterms require the identical arena entry, never just an equal hash.
#[derive(Debug, Eq, Hash, PartialEq)]
enum Leaf<'a> {
    Var(usize),
    Sort(LevelId),
    Const(crate::term::NameId, &'a [LevelId]),
    Other(u32),
}

fn leaf(arena: &Arena, id: ExprId) -> Leaf<'_> {
    match *arena.get(id) {
        Expr::BVar(i) => Leaf::Var(i),
        Expr::Sort(level) => Leaf::Sort(level),
        Expr::Const { name, ref levels } => Leaf::Const(name, levels),
        _ => Leaf::Other(id.index()),
    }
}

#[derive(Debug, Eq, Hash, PartialEq)]
enum ArgumentKey<'a> {
    Leaf(Leaf<'a>),
    Lambda(Leaf<'a>, Leaf<'a>),
}

fn argument_key<'a>(arena: &'a Arena, frame: &Frame) -> ArgumentKey<'a> {
    let Frame::Function { argument, .. } = frame else {
        unreachable!("checked application spine");
    };
    match *arena.get(*argument) {
        Expr::Lam { domain, body } => ArgumentKey::Lambda(leaf(arena, domain), leaf(arena, body)),
        _ => ArgumentKey::Leaf(leaf(arena, *argument)),
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn recursor_key() {
    use crate::term::model_expr_id as id;
    let vars: [usize; 4] = kani::any();
    let arena = Arena::model(vec![
        Expr::BVar(vars[0]),
        Expr::BVar(vars[1]),
        Expr::Lam {
            domain: id(0),
            body: id(1),
        },
        Expr::BVar(vars[2]),
        Expr::BVar(vars[3]),
        Expr::Lam {
            domain: id(3),
            body: id(4),
        },
    ]);
    let frame = |index| Frame::Function {
        application: id(0),
        argument: id(index),
    };
    let keys = |pair: [Frame; 2]| pair.map(|f| argument_key(&arena, &f));
    let left = keys([frame(2), frame(0)]);
    let right = keys([frame(5), frame(3)]);
    assert_eq!(left == right, vars[0] == vars[2] && vars[1] == vars[3]);
    assert_ne!(left, keys([frame(0), frame(2)]));
    kani::cover!(left == right);
    kani::cover!(vars[0] == vars[2] && vars[1] != vars[3]);
}

// These adapters are issued by checked formation. Reuse the iterative
// variable/application judgments where dependent inference can exhaust
// its depth or visit budget. Structure subterms cannot re-enter this path.
fn compact_recursor<'a, const DEFINITION: bool>(
    arena: &'a Arena,
    simple: &mut Simple<'a>,
    scope: &mut Scope<'a>,
    context: &[BinderType],
    decl: &crate::term::Signature,
    levels: &[LevelId],
    frames: &[Frame],
) -> Result<(BinderType, Option<BinderType>), CheckError> {
    match (&decl.recursor, frames) {
        (Some(Recursor::Enumeration(rec)), _) => {
            let id = enumeration::reduce(arena, context, scope, rec, levels, frames)?;
            let Expr::BVar(i) = *arena.get(id) else {
                return Err(Unsupported("computed enumeration branch"));
            };
            Ok((infer_variable(context, i)?, Some(BinderType::Var(i))))
        }
        (
            Some(Recursor::Structure(rec)),
            [
                Frame::Function {
                    argument: major, ..
                },
                Frame::Function {
                    argument: minor, ..
                },
                Frame::Function {
                    argument: motive, ..
                },
                Frame::Function {
                    argument: parameter,
                    ..
                },
            ],
        ) if DEFINITION => {
            let ty = structure::eliminate(
                arena,
                context,
                scope,
                simple,
                rec,
                levels,
                [*parameter, *motive, *minor, *major],
            )?;
            Ok((ty, None))
        }
        _ => Err(Unsupported("dependent recursor")),
    }
}

fn infer<'a, const DEFINITION: bool>(
    arena: &'a Arena,
    mut value: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope<'a>,
    simple: &mut Simple<'a>,
) -> Result<Inferred, CheckError> {
    let mut pending = Vec::new();
    let mut recursors = std::collections::HashMap::new();
    let mut prefix = 0;
    let mut prefixes = 1..=usize::MAX;
    'visit: loop {
        let mut inferred = match *arena.get(value) {
            Expr::Text(_) | Expr::Nat(_) | Expr::Let { .. } | Expr::Proj { .. } => {
                return Err(Unsupported("dependent term"));
            }
            Expr::Lam { domain, body } => {
                if matches!(arena.get(domain), Expr::App { .. }) {
                    pending.push(Frame::Annotation(body));
                    value = domain;
                    continue;
                }
                let binder = simple.binder(arena, context, domain, scope)?;
                context.push(binder);
                pending.push(Frame::Lambda(prefix));
                prefix = prefixes.next().ok_or(Unsupported("binder overflow"))?;
                value = body;
                continue;
            }
            Expr::App { function, argument } => {
                simple.budget.spend(1)?;
                pending.push(Frame::Function {
                    application: value,
                    argument,
                });
                value = function;
                continue;
            }
            Expr::BVar(index) => {
                let mut ty = vec![infer_variable(context, index)?];
                expand_result(&mut ty)?;
                Inferred {
                    body: (ty.len() == 1).then_some(BinderType::Var(index)),
                    ty,
                }
            }
            Expr::Const { name, ref levels } => {
                let decl = simple
                    .declarations
                    .get(&name)
                    .ok_or(Invalid("unknown constant"))?;
                if levels.len() != decl.params.len() {
                    return Err(Invalid("universe arity mismatch"));
                }
                let mut body = None;
                let ty = match (&decl.recursor, &decl.inductive) {
                    (Some(_), Some(info)) if simple.allows_scoped_products => {
                        let (start, application) =
                            recursor_spine(&pending, product::recursor_arity(info)?)
                                .ok_or(Unsupported("partial recursor application"))?;
                        let key = (
                            prefix,
                            name,
                            levels.as_ref(),
                            pending[start..]
                                .iter()
                                .map(|f| argument_key(arena, f))
                                .collect::<Vec<_>>(),
                        );
                        let (result, selected) = match recursors.entry(key) {
                            std::collections::hash_map::Entry::Occupied(hit) => *hit.get(),
                            std::collections::hash_map::Entry::Vacant(slot) => {
                                let result = compact_recursor::<DEFINITION>(
                                    arena,
                                    simple,
                                    scope,
                                    context,
                                    decl,
                                    levels,
                                    &pending[start..],
                                );
                                *slot.insert(match result {
                                    Err(Unsupported(_)) => product::recursor_judgment(
                                        arena,
                                        simple,
                                        scope,
                                        context,
                                        application,
                                    )?,
                                    other => other?,
                                })
                            }
                        };
                        pending.truncate(start);
                        body = selected;
                        vec![result]
                    }
                    (Some(Recursor::Structure(_)), _) => {
                        return Err(Unsupported("partial structure recursor"));
                    }
                    (Some(Recursor::Enumeration(_)), _) => {
                        return Err(Unsupported("partial enumeration recursor"));
                    }
                    (Some(Recursor::Direct), _) => {
                        return Err(Unsupported("direct recursion elimination"));
                    }
                    (Some(Recursor::Indexed(_)), _) => return Err(Unsupported("indexed recursor")),
                    (None, _) => {
                        let mut signature =
                            scope.with_arguments(&decl.params, levels, |instance| {
                                definition::signature(arena, decl.ty, instance, simple)
                            })?;
                        signature.reverse();
                        signature
                    }
                };
                Inferred { ty, body }
            }
            Expr::Pi { .. } if DEFINITION => {
                let sort =
                    definition::product_sort(arena, value, context, scope, simple.declarations)?;
                Inferred {
                    ty: vec![BinderType::Sort(sort)],
                    body: None,
                }
            }
            Expr::Pi { .. } => {
                if !simple.allows_scoped_products {
                    return Err(Unsupported("product as a term"));
                }
                let arrow = check_domain(arena, context, value, scope, simple.declarations);
                let body = match arrow {
                    Err(product::DOMAIN) => return Err(Unsupported("product as a term")),
                    result => result?,
                };
                Inferred {
                    ty: vec![BinderType::Sort(0)],
                    body: Some(body),
                }
            }
            Expr::Sort(level) => Inferred {
                ty: vec![BinderType::Sort(scope.sort_type(level)?)],
                body: Some(BinderType::Sort(scope.sort(level)?)),
            },
        };
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Annotation(body) => {
                    context.push(inferred.as_type()?);
                    pending.push(Frame::Lambda(prefix));
                    prefix = prefixes.next().ok_or(Unsupported("binder overflow"))?;
                    value = body;
                    continue 'visit;
                }
                Frame::Lambda(parent) => {
                    prefix = parent;
                    inferred.ty.push(context.pop().expect("lambda binder"));
                }
                Frame::Function { argument, .. } => {
                    if inferred.ty.len() < 2 {
                        return Err(Invalid("expected a function"));
                    }
                    simple.budget.spend(inferred.ty.len())?;
                    pending.push(Frame::Argument(inferred));
                    value = argument;
                    continue 'visit;
                }
                Frame::Argument(function) => {
                    inferred = function.apply(inferred)?;
                    if matches!(inferred.ty[0], BinderType::Arrow(..)) {
                        expand_result(&mut inferred.ty)?;
                        inferred.body = None;
                    }
                }
            }
        }
        return Ok(inferred);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::NameId;

    #[test]
    fn recursor_dispatch_precedes_argument_collection() {
        use crate::term::{EnumerationRecursor, Signature, StructureRecursor};

        let mut terms = Terms::default();
        let name = NameId(1);
        let family = NameId(2);
        let ty = terms.add(Expr::Sort(LevelId::ZERO));
        let value = terms.add(Expr::Const {
            name,
            levels: Box::new([]),
        });
        let check = |recursor| {
            let declaration = Signature {
                name,
                params: vec![],
                ty,
                inductive: None,
                body: None,
                recursor: Some(recursor),
            };
            let declarations = Declarations::from([(name, declaration)]);
            let mut scope = Scope::new(&terms.arena.levels, &[]).unwrap();
            infer::<true>(
                &terms.arena,
                value,
                &mut LocalContext::new(),
                &mut scope,
                &mut Simple::new(&declarations, true),
            )
            .map(|inferred| inferred.ty)
        };
        let structure = Recursor::Structure(StructureRecursor {
            family,
            constructor: NameId(3),
            field_arity: 1,
        });
        assert_eq!(
            check(structure),
            Err(Unsupported("partial structure recursor"))
        );
        assert_eq!(
            check(Recursor::Direct),
            Err(Unsupported("direct recursion elimination"))
        );
        for constructors in [vec![], vec![NameId(4), NameId(3)]] {
            let enumeration = Recursor::Enumeration(Box::new(EnumerationRecursor {
                family,
                constructors: constructors.into_boxed_slice(),
            }));
            assert_eq!(
                check(enumeration),
                Err(Unsupported("partial enumeration recursor"))
            );
        }
    }

    fn check_theorem(
        arena: &Arena,
        theorem: &Theorem,
        declarations: &Declarations,
        cache: &mut PrefixCache,
    ) -> Result<(), CheckError> {
        check_declaration(arena, theorem, declarations, Judgment::Theorem(cache), true)
    }

    #[test]
    fn shared_domains_checked_once() {
        DOMAIN_CHECKS.set(0);
        crate::check_export(&include_bytes!("../tests/fixtures/identity.ndjson")[..]).unwrap();
        assert_eq!(DOMAIN_CHECKS.get(), 2);
    }

    #[test]
    #[ignore = "requires a diagnostic export"]
    fn prefix_cache_diagnostics() {
        let path = std::env::var_os("LEANFISH_DIAGNOSTIC_INPUT").unwrap();
        let bytes = std::fs::read(&path).unwrap();
        for mut cache in [PrefixCache::new(0), PrefixCache::default()] {
            DOMAIN_CHECKS.set(0);
            crate::check_stream(&bytes[..], &mut cache).unwrap();
            eprintln!(
                "{path:?}: {} domain checks, {:?}, {} peak bytes",
                DOMAIN_CHECKS.get(),
                cache.stats,
                cache.storage_bytes()
            );
        }
    }

    #[derive(Default)]
    struct Terms {
        arena: Arena,
        next: u32,
    }

    impl Terms {
        fn primitives(&mut self) -> [ExprId; 3] {
            [Expr::Sort(LevelId::ZERO), Expr::BVar(0), Expr::BVar(1)].map(|expr| self.add(expr))
        }

        fn add(&mut self, expr: Expr) -> ExprId {
            let id = self.arena.push(self.next, expr).unwrap();
            self.next += 1;
            id
        }

        fn paired(&mut self, domains: &[ExprId], mut ty: ExprId, mut value: ExprId) -> Theorem {
            for &domain in domains.iter().rev() {
                ty = self.add(Expr::Pi { domain, body: ty });
                value = self.add(Expr::Lam {
                    domain,
                    body: value,
                });
            }
            Theorem {
                name: NameId(1),
                params: Vec::new(),
                ty,
                value,
            }
        }

        fn compare(&self, cache: &mut PrefixCache, theorem: &Theorem) -> Result<(), CheckError> {
            let declarations = Declarations::new();
            let fresh = check_theorem(
                &self.arena,
                theorem,
                &declarations,
                &mut PrefixCache::new(0),
            );
            let cached = check_theorem(&self.arena, theorem, &declarations, cache);
            assert_eq!(cached, fresh, "{theorem:?}");
            cached
        }
    }

    #[test]
    fn pending_applications_charge_shared_spines_before_visiting_arguments() {
        let binders = 64;
        let applications = 8;
        let mut terms = Terms::default();
        let [domain, zero, _] = terms.primitives();
        let mut function = zero;
        for _ in 0..binders {
            function = terms.add(Expr::Lam {
                domain,
                body: function,
            });
        }
        let mut argument = zero;
        for _ in 0..applications {
            argument = terms.add(Expr::App { function, argument });
        }
        let check = |steps: usize, mut context| {
            let declarations = Declarations::new();
            let mut simple = Simple::new(&declarations, false);
            simple.budget.spend(Budget::LIMIT - steps).unwrap();
            let mut scope = Scope::new(&terms.arena.levels, &[]).unwrap();
            infer::<false>(
                &terms.arena,
                argument,
                &mut context,
                &mut scope,
                &mut simple,
            )
            .err()
        };
        let cost = applications * (1 + binders + 1);
        assert_eq!(
            check(cost - 1, vec![]),
            Some(Unsupported("beta work limit"))
        );
        assert_eq!(check(cost, vec![]), Some(Invalid("unbound variable")));
        assert_eq!(
            check(cost, vec![BinderType::Sort(0)]),
            Some(Invalid("argument type mismatch"))
        );
    }

    #[test]
    fn prefix_cache_reuses_only_successes() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let valid = terms.paired(&[prop, zero], one, zero);
        let mut cache = PrefixCache::default();
        DOMAIN_CHECKS.set(0);
        check_theorem(&terms.arena, &valid, &Declarations::new(), &mut cache).unwrap();
        assert_eq!(DOMAIN_CHECKS.get(), 2);
        let alias = terms.add(Expr::BVar(0));
        let second = terms.paired(&[prop, alias], one, zero);
        terms.compare(&mut cache, &second).unwrap();
        assert_eq!(DOMAIN_CHECKS.get(), 4);
        for domain in [zero, valid.ty, valid.value] {
            let bad = terms.paired(&[prop, zero, domain], one, zero);
            for _ in 0..2 {
                terms.compare(&mut cache, &bad).unwrap_err();
                assert_eq!(cache.rows, [BinderType::Sort(0), BinderType::Var(0)]);
            }
        }
    }

    #[test]
    fn prefix_cache_requires_empty_universe_scope() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let mut cache = PrefixCache::default();
        let mut theorem = terms.paired(&[prop, zero], one, zero);
        terms.compare(&mut cache, &theorem).unwrap();
        theorem.params = vec![NameId(2)];
        terms.compare(&mut cache, &theorem).unwrap();
        theorem.params.push(NameId(2));
        terms.compare(&mut cache, &theorem).unwrap_err();
        assert_eq!(cache.stats.lookups, 2);
        let level = terms
            .arena
            .levels
            .push(1, crate::level::Level::Succ(LevelId::ZERO))
            .unwrap();
        let sort = terms.add(Expr::Sort(level));
        let higher = terms.paired(&[sort, zero], one, zero);
        assert_eq!(
            terms.compare(&mut cache, &higher),
            Err(Invalid("expected a proposition"))
        );
        assert_eq!(cache.stats.hits, 0);
        assert_eq!(cache.stats.fallbacks, 1);
    }

    #[test]
    fn prefix_cache_context_identity() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let two = terms.add(Expr::BVar(2));
        let mut cache = PrefixCache::default();
        let valid = terms.paired(&[prop, prop, zero], one, zero);
        terms.compare(&mut cache, &valid).unwrap();
        for domains in [&[prop, one][..], &[prop, zero, zero], &[zero]] {
            let bad = terms.paired(domains, one, zero);
            terms.compare(&mut cache, &bad).unwrap_err();
        }
        let changed = terms.paired(&[prop, zero, one], two, zero);
        terms.compare(&mut cache, &changed).unwrap();
        assert_eq!(cache.stats.hits, 3);
    }

    #[test]
    fn prefix_cache_collision_preserves_identity() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let mut cache = PrefixCache::default();
        let valid = terms.paired(&[prop, prop, zero], one, zero);
        let wrong = terms.paired(&[prop, prop, one], one, zero);
        terms.compare(&mut cache, &valid).unwrap();
        assert_eq!(
            terms.compare(&mut cache, &wrong),
            Err(Invalid("proof type mismatch"))
        );
        assert_eq!(cache.stats.fallbacks, 1);
        terms.compare(&mut cache, &valid).unwrap();
        assert_eq!(cache.stats.hits, 5);
    }

    #[test]
    fn prefix_cache_shadowing_and_application() {
        let mut terms = Terms::default();
        let prop = terms.add(Expr::Sort(LevelId::ZERO));
        let [zero, one, two, three, four] =
            [0, 1, 2, 3, 4].map(|index| terms.add(Expr::BVar(index)));
        let mut cache = PrefixCache::default();
        let domains = [prop, prop, one];
        let warm = terms.paired(&domains, two, zero);
        terms.compare(&mut cache, &warm).unwrap();
        let identity = terms.paired(&[prop, zero], one, zero);
        for (argument, expected) in [(two, Ok(())), (one, Err(Invalid("argument type mismatch")))] {
            let function = terms.add(Expr::App {
                function: identity.value,
                argument,
            });
            let proof = terms.add(Expr::App {
                function,
                argument: zero,
            });
            let theorem = terms.paired(&domains, two, proof);
            assert_eq!(terms.compare(&mut cache, &theorem), expected);
        }
        let proof = terms.add(Expr::App {
            function: warm.value,
            argument: two,
        });
        for (domain, goal, expected) in [
            (three, four, Ok(())),
            (zero, one, Err(Invalid("proof type mismatch"))),
        ] {
            let residual = terms.paired(&[prop, domain], goal, zero);
            let theorem = terms.paired(&domains, residual.ty, proof);
            assert_eq!(terms.compare(&mut cache, &theorem), expected);
        }
        assert_eq!(cache.stats.hits, 12);
    }

    #[test]
    fn prefix_cache_borrows_only_the_matched_rows() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let two = terms.add(Expr::BVar(2));
        let mut cache = PrefixCache::default();
        let warm = terms.paired(&[prop, zero, one], two, zero);
        let short = terms.paired(&[prop, zero], one, zero);
        let escaped = terms.paired(&[prop, zero], one, two);
        terms.compare(&mut cache, &warm).unwrap();
        terms.compare(&mut cache, &short).unwrap();
        assert_eq!(
            terms.compare(&mut cache, &escaped),
            Err(Invalid("unbound variable"))
        );
        assert_eq!(cache.stats.borrowed_tails, 3);
        assert_eq!(cache.rows.len(), 3);
    }

    #[test]
    fn prefix_cache_invalid_tail() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let escaped = terms.add(Expr::BVar(2));
        let mut cache = PrefixCache::default();
        let valid = terms.paired(&[prop, zero], one, zero);
        terms.compare(&mut cache, &valid).unwrap();
        for (ty, value) in [(zero, zero), (one, escaped), (one, one), (one, valid.ty)] {
            let bad = terms.paired(&[prop, zero], ty, value);
            terms.compare(&mut cache, &bad).unwrap_err();
        }
        assert_eq!(cache.stats.hits, 8);
    }

    #[test]
    fn prefix_cache_capacity_fallback() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let mut cache = PrefixCache::new(1);
        let valid = terms.paired(&[prop, zero], one, zero);
        let bad = terms.paired(&[prop, one], one, zero);
        terms.compare(&mut cache, &valid).unwrap();
        terms.compare(&mut cache, &bad).unwrap_err();
        terms.compare(&mut cache, &valid).unwrap();
        assert_eq!(cache.rows, [BinderType::Sort(0)]);
        assert_eq!(cache.stats.fallbacks, 3);
        assert_eq!(cache.stats.hits, 2);
    }

    #[test]
    fn prefix_cache_statistics() {
        let mut cache = PrefixCache::default();
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let valid = terms.paired(&[prop, zero], one, zero);
        let distinct = terms.paired(&[prop, prop, zero], one, zero);
        DOMAIN_CHECKS.set(0);
        for theorem in [&valid, &valid, &distinct] {
            check_theorem(&terms.arena, theorem, &Declarations::new(), &mut cache).unwrap();
        }
        assert_eq!(cache.stats.lookups, 6);
        assert_eq!(cache.stats.hits, 3);
        assert_eq!(cache.stats.misses, 3);
        assert_eq!(cache.stats.fallbacks, 1);
        assert_eq!(DOMAIN_CHECKS.get(), 4);
        assert_eq!(
            cache.storage_bytes(),
            size_of::<PrefixCache>() + PREFIX_LIMIT * size_of::<BinderType>()
        );
    }

    fn separate(arena: &Arena, theorem: &Theorem) -> Result<(), CheckError> {
        let mut scope = Scope::new(&arena.levels, &theorem.params)?;
        let declarations = Declarations::new();
        let mut simple = Simple::new(&declarations, true);
        let expected = check_prop(
            arena,
            theorem.ty,
            &mut LocalContext::new(),
            &mut scope,
            &mut simple,
        )?;
        if infer::<false>(
            arena,
            theorem.value,
            &mut LocalContext::new(),
            &mut scope,
            &mut simple,
        )?
        .ty != expected
        {
            return Err(Invalid("proof type mismatch"));
        }
        Ok(())
    }

    #[test]
    fn paired_binders_match_separate_walks() {
        use Expr::{App, BVar, Lam, Pi, Sort};
        let mut terms = Terms::default();
        let mut add = |expr| terms.add(expr);
        let prop = add(Sort(crate::level::LevelId::ZERO));
        let newest = add(BVar(0));
        let alias = add(BVar(0));
        let outer = add(BVar(1));
        let escaped = add(BVar(2));
        let product = add(Pi {
            domain: outer,
            body: escaped,
        });
        let lambda = add(Lam {
            domain: outer,
            body: newest,
        });
        let app = add(App {
            function: lambda,
            argument: newest,
        });
        let choices = [prop, newest, alias, outer, escaped, product, lambda, app];
        let mut types = Vec::new();
        let mut proofs = Vec::new();
        for domain in choices {
            for body in choices {
                let ty = add(Pi { domain, body });
                let value = add(Lam { domain, body });
                types.push(add(Pi {
                    domain: prop,
                    body: ty,
                }));
                proofs.push(add(Lam {
                    domain: prop,
                    body: value,
                }));
            }
        }
        let mut cache = PrefixCache::default();
        for ty in types {
            for &value in &proofs {
                let theorem = Theorem {
                    name: NameId(1),
                    params: Vec::new(),
                    ty,
                    value,
                };
                let declarations = Declarations::new();
                let mut simple = Simple::new(&declarations, true);
                let proof = check_simple(&terms.arena, &theorem, &mut simple, &mut cache);
                assert_eq!(proof, separate(&terms.arena, &theorem), "{theorem:?}");
                let definition = definition::check_definition(&terms.arena, &theorem, &mut simple);
                for (is_theorem, fast) in [(true, proof), (false, definition)] {
                    if !matches!(fast, Err(Unsupported(_))) {
                        let shared =
                            product::check(&terms.arena, &theorem, &declarations, is_theorem);
                        assert_eq!(
                            fast.is_ok(),
                            shared.is_ok(),
                            "{theorem:?}: {fast:?} vs {shared:?}"
                        );
                    }
                }
                let _ = terms.compare(&mut cache, &theorem);
            }
        }
    }
}
