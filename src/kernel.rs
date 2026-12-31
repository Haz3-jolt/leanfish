use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, apply, lookup};
use crate::level::{LevelId, Scope};
use crate::term::{Arena, Expr, ExprId, Theorem};
use lets::Lets;

mod definition;
#[cfg(any(test, kani))]
mod eta;
mod lets;
mod product;

pub(super) use definition::check_definition as check_simple_definition;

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
        sort: impl FnOnce(LevelId) -> Result<usize, CheckError>,
    ) -> Result<PrefixStep, CheckError> {
        let key = match *expr {
            Expr::Sort(LevelId::ZERO) => BinderType::Sort(0),
            Expr::BVar(index) => BinderType::Var(index),
            _ => return Ok(PrefixStep::Fallback),
        };
        if rows.get(parent) == Some(&key) {
            Ok(PrefixStep::Hit)
        } else if parent == rows.len() && parent < limit {
            check_domain(rows, expr, sort).map(PrefixStep::Append)
        } else {
            Ok(PrefixStep::Fallback)
        }
    }

    fn extend(
        &mut self,
        parent: usize,
        expr: &Expr,
        scope: &mut Scope,
    ) -> Result<bool, CheckError> {
        let step = Self::step(&self.rows, self.limit, parent, expr, |id| scope.sort(id));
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

pub fn check_definition(arena: &Arena, declaration: &Theorem) -> Result<(), CheckError> {
    match definition::check_definition(arena, declaration) {
        Err(product::DOMAIN) => product::check(arena, declaration, false),
        result => result,
    }
}

pub fn check_theorem(
    arena: &Arena,
    theorem: &Theorem,
    cache: &mut PrefixCache,
) -> Result<(), CheckError> {
    match check_simple(arena, theorem, cache) {
        Err(product::DOMAIN) => product::check(arena, theorem, true),
        result => result,
    }
}

pub(super) fn check_simple(
    arena: &Arena,
    theorem: &Theorem,
    cache: &mut PrefixCache,
) -> Result<(), CheckError> {
    let mut scope = Scope::new(&arena.levels, &theorem.params)?;
    let mut prefix = 0;
    let mut local = (!theorem.params.is_empty() || cache.limit == 0).then(LocalContext::new);
    let mut ty = theorem.ty;
    let mut value = theorem.value;
    while let (
        Expr::Pi { domain, body },
        Expr::Lam {
            domain: annotation,
            body: proof,
        },
    ) = (*arena.get(ty), *arena.get(value))
    {
        if domain != annotation {
            break;
        }
        let expr = arena.get(domain);
        if matches!(expr, Expr::Let { .. }) {
            break;
        }
        if local.is_none() && cache.extend(prefix, expr, &mut scope)? {
            prefix += 1;
        } else {
            let context = local.get_or_insert_with(|| cache.replay(prefix));
            context.push(check_domain(context, expr, |id| scope.sort(id))?);
        }
        ty = body;
        value = proof;
    }
    if local.is_none()
        && let (Expr::BVar(goal), Expr::BVar(proof)) = (*arena.get(ty), *arena.get(value))
    {
        #[cfg(test)]
        {
            cache.stats.borrowed_tails += 1;
        }
        return check_variable_tail(&cache.rows[..prefix], goal, proof);
    }
    let mut context = local.unwrap_or_else(|| cache.replay(prefix));
    let expected = check_prop(arena, ty, &mut context, &mut scope)?;
    if infer::<false>(arena, value, context, &mut scope)? != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
}

fn type_universe(context: &[BinderType], index: usize) -> Result<usize, CheckError> {
    match lookup(context, index) {
        Some(BinderType::Sort(universe)) => Ok(universe),
        Some(BinderType::Var(_)) => Err(Invalid("term used as a type")),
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

fn check_domain(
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
        Expr::App { .. } => Err(Unsupported("application in a type")),
        Expr::Let { .. } => Err(Unsupported("nested let annotation")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
    }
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
    let inserted = PrefixCache::step(&rows[..parent], rows.len(), parent, &original, zero_sort);
    let Ok(stored) = check_domain(&rows[..parent], &original, zero_sort) else {
        kani::cover!(true);
        assert!(inserted.is_err());
        return;
    };
    assert!(matches!(inserted, Ok(PrefixStep::Append(entry)) if entry == stored));
    rows[parent] = stored;

    let expr = domain();
    let probe = PrefixCache::step(&rows[..depth], rows.len(), parent, &expr, zero_sort);
    if check_domain(&rows[..parent], &expr, zero_sort).ok() != Some(stored) {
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

fn check_prop(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
    scope: &mut Scope,
) -> Result<Vec<BinderType>, CheckError> {
    let prefix = context.len();
    let mut lets = Lets::default();
    loop {
        match lets.head(arena, ty, context, scope)? {
            Expr::Pi { domain, body } => {
                context.push(lets.domain(arena, domain, context, scope)?);
                ty = body;
            }
            Expr::BVar(index) => {
                context.push(check_goal(context, index)?);
                return Ok(context.drain(prefix..).rev().collect());
            }
            Expr::App { .. } => return Err(Unsupported("application in a type")),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn infer<const PRODUCT_VALUES: bool>(
    arena: &Arena,
    value: ExprId,
    mut context: LocalContext,
    scope: &mut Scope,
) -> Result<Vec<BinderType>, CheckError> {
    enum Frame {
        Lambda,
        Function(ExprId, usize),
        Argument(Vec<BinderType>, Option<usize>),
    }
    let mut pending = Vec::new();
    let mut lets = Lets::default();
    let mut expr = lets.head(arena, value, &context, scope)?;
    'visit: loop {
        let mut ty = match expr {
            Expr::Lam { domain, body } => {
                context.push(lets.domain(arena, domain, &context, scope)?);
                pending.push(Frame::Lambda);
                expr = lets.head(arena, body, &context, scope)?;
                continue;
            }
            Expr::App { function, argument } => {
                pending.push(Frame::Function(argument, lets.len()));
                expr = lets.head(arena, function, &context, scope)?;
                continue;
            }
            Expr::Let { .. } => return Err(Unsupported("unreduced let")),
            Expr::BVar(index) => vec![infer_variable(&context, index)?],
            Expr::Pi { .. } if PRODUCT_VALUES => {
                let sort = definition::product_sort(arena, expr, &mut context, &mut lets, scope)?;
                vec![BinderType::Sort(sort)]
            }
            Expr::Pi { .. } => return Err(Unsupported("product as a term")),
            Expr::Sort(level) => vec![BinderType::Sort(scope.sort_type(level)?)],
        };
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Lambda => ty.push(context.pop().expect("lambda binder")),
                Frame::Function(argument, saved) => {
                    if ty.len() < 2 {
                        return Err(Invalid("expected a function"));
                    }
                    lets.truncate(saved);
                    expr = lets.head(arena, argument, &context, scope)?;
                    let variable = match expr {
                        Expr::BVar(index) => Some(index),
                        _ => None,
                    };
                    pending.push(Frame::Argument(ty, variable));
                    continue 'visit;
                }
                Frame::Argument(mut function, variable) => {
                    if let [domain @ BinderType::Sort(_)] = ty.as_slice()
                        && function.last() == Some(domain)
                        && variable.is_none()
                    {
                        return Err(Unsupported("computed type argument"));
                    }
                    let length = apply(&mut function, &ty, variable)
                        .ok_or(Invalid("argument type mismatch"))?;
                    function.truncate(length);
                    ty = function;
                }
            }
        }
        return Ok(ty);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::NameId;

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
            let fresh = check_theorem(&self.arena, theorem, &mut PrefixCache::new(0));
            let cached = check_theorem(&self.arena, theorem, cache);
            assert_eq!(cached, fresh, "{theorem:?}");
            cached
        }
    }

    #[test]
    fn let_sort_and_dependent_identity() {
        let mut terms = Terms::default();
        let [prop, zero, _] = terms.primitives();
        let level = terms
            .arena
            .levels
            .push(1, crate::level::Level::Succ(LevelId::ZERO))
            .unwrap();
        let ty = terms.add(Expr::Sort(level));
        let identity = terms.add(Expr::Lam {
            domain: zero,
            body: zero,
        });
        let [alias, dependent] = [zero, identity].map(|body| {
            terms.add(Expr::Let {
                ty,
                value: prop,
                body,
            })
        });
        let arena = &terms.arena;
        let mut scope = Scope::new(&arena.levels, &[]).unwrap();
        let sort = BinderType::Sort(scope.sort(level).unwrap());
        assert_eq!(
            infer::<true>(arena, alias, vec![], &mut scope),
            Ok(vec![sort])
        );
        assert_eq!(
            infer::<true>(arena, dependent, vec![], &mut scope),
            Ok(vec![BinderType::Sort(0); 2])
        );
        assert_eq!(
            Lets::default().domain(arena, alias, &[], &mut scope),
            Ok(BinderType::Sort(0))
        );
    }

    #[test]
    fn let_matches_lambda_application() {
        let mut terms = Terms::default();
        let [prop, zero, _] = terms.primitives();
        for depth in 0..6 {
            for index in 0..=depth + 3 {
                let domain = terms.add(Expr::BVar(index));
                let mut body = terms.add(Expr::Lam { domain, body: zero });
                for _ in 0..depth {
                    body = terms.add(Expr::Lam { domain: prop, body });
                }
                let function = terms.add(Expr::Lam { domain: prop, body });
                for argument in 0..=2 {
                    let value = terms.add(Expr::BVar(argument));
                    let binding = terms.add(Expr::Let {
                        ty: prop,
                        value,
                        body,
                    });
                    let applied = terms.add(Expr::App {
                        function,
                        argument: value,
                    });
                    let arena = &terms.arena;
                    let mut scope = Scope::new(&arena.levels, &[]).unwrap();
                    let mut check =
                        |id| infer::<false>(arena, id, vec![BinderType::Sort(0); 2], &mut scope);
                    let result = check(binding);
                    assert_eq!(result.is_ok(), argument < 2 && index < depth + 3);
                    assert_eq!(result.ok(), check(applied).ok());
                }
            }
        }
    }

    #[test]
    fn prefix_cache_reuses_only_successes() {
        let mut terms = Terms::default();
        let [prop, zero, one] = terms.primitives();
        let valid = terms.paired(&[prop, zero], one, zero);
        let mut cache = PrefixCache::default();
        DOMAIN_CHECKS.set(0);
        check_theorem(&terms.arena, &valid, &mut cache).unwrap();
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
            check_theorem(&terms.arena, theorem, &mut cache).unwrap();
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
        let expected = check_prop(arena, theorem.ty, &mut LocalContext::new(), &mut scope)?;
        if infer::<false>(arena, theorem.value, LocalContext::new(), &mut scope)? != expected {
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
                assert_eq!(
                    check_simple(&terms.arena, &theorem, &mut cache),
                    separate(&terms.arena, &theorem),
                    "{theorem:?}"
                );
                let _ = terms.compare(&mut cache, &theorem);
            }
        }
    }
}
