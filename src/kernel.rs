use crate::CheckError::{self, Invalid, Unsupported};
use crate::context::{BinderType, LocalContext, apply, lookup};
use crate::term::{Arena, Expr, ExprId, Theorem};

const PREFIX_LIMIT: usize = 1024;
type PrefixId = usize;

enum DomainUse {
    Prop0,
    BVar(usize),
}

struct PrefixKey {
    parent: PrefixId,
    domain: DomainUse,
}

enum PrefixStep {
    Hit,
    Append(BinderType),
    Fallback,
}

impl PrefixKey {
    fn matches(&self, rows: &[BinderType]) -> bool {
        let entry = match self.domain {
            DomainUse::Prop0 => BinderType::Prop,
            DomainUse::BVar(index) => BinderType::Var(index),
        };
        rows.get(self.parent) == Some(&entry)
    }
}

#[cfg(test)]
#[derive(Debug, Default)]
struct Statistics {
    lookups: usize,
    hits: usize,
    misses: usize,
    fallbacks: usize,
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
        parent: PrefixId,
        expr: &Expr,
    ) -> Result<PrefixStep, CheckError> {
        let domain = match *expr {
            Expr::Prop => DomainUse::Prop0,
            Expr::BVar(index) => DomainUse::BVar(index),
            _ => return Ok(PrefixStep::Fallback),
        };
        let key = PrefixKey { parent, domain };
        if key.matches(rows) {
            Ok(PrefixStep::Hit)
        } else if parent == rows.len() && parent < limit {
            check_domain(rows, expr).map(PrefixStep::Append)
        } else {
            Ok(PrefixStep::Fallback)
        }
    }

    fn extend(&mut self, parent: PrefixId, expr: &Expr) -> Result<bool, CheckError> {
        #[cfg(test)]
        if self.limit == 0 {
            return Ok(false);
        }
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

    fn replay(&self, prefix: PrefixId) -> LocalContext {
        if prefix == 0 {
            return LocalContext::new();
        }
        let mut context = LocalContext::with_capacity(prefix + 1);
        context.extend_from_slice(&self.rows[..prefix]);
        context
    }
}

pub fn check_theorem(
    arena: &Arena,
    theorem: &Theorem,
    cache: &mut PrefixCache,
) -> Result<(), CheckError> {
    let mut prefix = 0;
    let mut local = None;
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
        if local.is_none() && cache.extend(prefix, expr)? {
            prefix += 1;
        } else {
            let context = local.get_or_insert_with(|| cache.replay(prefix));
            context.push(check_domain(context, expr)?);
        }
        ty = body;
        value = proof;
    }
    let mut context = local.unwrap_or_else(|| cache.replay(prefix));
    let expected = check_prop(arena, ty, &mut context)?;
    if infer(arena, value, context)? != expected {
        return Err(Invalid("proof type mismatch"));
    }
    Ok(())
}

fn check_prop_var(context: &[BinderType], index: usize) -> Result<(), CheckError> {
    match lookup(context, index) {
        Some(BinderType::Prop) => Ok(()),
        Some(BinderType::Var(_)) => Err(Invalid("proof used as a proposition")),
        None => Err(Invalid("unbound proposition variable")),
    }
}

#[cfg(test)]
thread_local! {
    static DOMAIN_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn check_domain(context: &[BinderType], expr: &Expr) -> Result<BinderType, CheckError> {
    #[cfg(test)]
    DOMAIN_CHECKS.set(DOMAIN_CHECKS.get() + 1);
    match *expr {
        Expr::Prop => Ok(BinderType::Prop),
        Expr::BVar(index) => {
            check_prop_var(context, index)?;
            Ok(BinderType::Var(index))
        }
        Expr::Pi { .. } => Err(Unsupported("product as a binder domain")),
        Expr::App { .. } => Err(Unsupported("application in a type")),
        Expr::Lam { .. } => Err(Invalid("lambda used as a type")),
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(9)]
fn prefix_reuse_matches_validation() {
    fn domain() -> Expr {
        if kani::any() {
            Expr::Prop
        } else {
            Expr::BVar(kani::any())
        }
    }

    let mut rows: [BinderType; 8] = kani::any();
    let parent: usize = kani::any();
    let depth: usize = kani::any();
    kani::assume(parent < depth && depth <= rows.len());
    let original = domain();
    let inserted = PrefixCache::step(&rows[..parent], rows.len(), parent, &original);
    let Ok(stored) = check_domain(&rows[..parent], &original) else {
        kani::cover!(true);
        assert!(inserted.is_err());
        return;
    };
    assert!(matches!(inserted, Ok(PrefixStep::Append(entry)) if entry == stored));
    rows[parent] = stored;

    let expr = domain();
    let probe = PrefixCache::step(&rows[..depth], rows.len(), parent, &expr);
    if check_domain(&rows[..parent], &expr).ok() != Some(stored) {
        kani::cover!(true);
        assert!(matches!(probe, Ok(PrefixStep::Fallback)));
        return;
    }
    kani::cover!(stored == BinderType::Prop);
    kani::cover!(parent == 7 && stored == BinderType::Var(6));
    assert!(matches!(probe, Ok(PrefixStep::Hit)));
}

fn check_prop(
    arena: &Arena,
    mut ty: ExprId,
    context: &mut LocalContext,
) -> Result<Vec<BinderType>, CheckError> {
    let prefix = context.len();
    loop {
        match *arena.get(ty) {
            Expr::Pi { domain, body } => {
                context.push(check_domain(context, arena.get(domain))?);
                ty = body;
            }
            Expr::BVar(index) => {
                check_prop_var(context, index)?;
                context.push(BinderType::Var(index));
                return Ok(context.drain(prefix..).rev().collect());
            }
            Expr::App { .. } => return Err(Unsupported("application in a type")),
            _ => return Err(Invalid("expected a proposition")),
        }
    }
}

fn infer(
    arena: &Arena,
    mut value: ExprId,
    mut context: LocalContext,
) -> Result<Vec<BinderType>, CheckError> {
    enum Frame {
        Lambda,
        Function(ExprId),
        Argument(Vec<BinderType>, Option<usize>),
    }
    let mut pending = Vec::new();
    'visit: loop {
        let mut ty = match *arena.get(value) {
            Expr::Lam { domain, body } => {
                context.push(check_domain(&context, arena.get(domain))?);
                pending.push(Frame::Lambda);
                value = body;
                continue;
            }
            Expr::App { function, argument } => {
                pending.push(Frame::Function(argument));
                value = function;
                continue;
            }
            Expr::BVar(index) => vec![lookup(&context, index).ok_or(Invalid("unbound variable"))?],
            Expr::Pi { .. } => return Err(Unsupported("product as a term")),
            Expr::Prop => return Err(Invalid("unexpected sort")),
        };
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Lambda => ty.push(context.pop().expect("lambda binder")),
                Frame::Function(argument) => {
                    if ty.len() < 2 {
                        return Err(Invalid("expected a function"));
                    }
                    let variable = match *arena.get(argument) {
                        Expr::BVar(index) => Some(index),
                        _ => None,
                    };
                    pending.push(Frame::Argument(ty, variable));
                    value = argument;
                    continue 'visit;
                }
                Frame::Argument(mut function, variable) => {
                    if function.last() == Some(&BinderType::Prop)
                        && ty == [BinderType::Prop]
                        && variable.is_none()
                    {
                        return Err(Unsupported("computed proposition argument"));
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
            [Expr::Prop, Expr::BVar(0), Expr::BVar(1)].map(|expr| self.add(expr))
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
                assert_eq!(cache.rows, [BinderType::Prop, BinderType::Var(0)]);
            }
        }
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
        let prop = terms.add(Expr::Prop);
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
        assert_eq!(cache.rows, [BinderType::Prop]);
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
        let expected = check_prop(arena, theorem.ty, &mut LocalContext::new())?;
        if infer(arena, theorem.value, LocalContext::new())? != expected {
            return Err(Invalid("proof type mismatch"));
        }
        Ok(())
    }

    #[test]
    fn paired_binders_match_separate_walks() {
        use Expr::{App, BVar, Lam, Pi, Prop};
        let mut terms = Terms::default();
        let mut add = |expr| terms.add(expr);
        let prop = add(Prop);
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
        let arena = terms.arena;
        let mut cache = PrefixCache::default();
        let mut off = PrefixCache::new(0);
        for ty in types {
            for &value in &proofs {
                let theorem = Theorem {
                    name: NameId(1),
                    ty,
                    value,
                };
                let expected = separate(&arena, &theorem);
                for mode in [&mut cache, &mut off] {
                    assert_eq!(
                        check_theorem(&arena, &theorem, mode),
                        expected,
                        "{theorem:?}"
                    );
                }
            }
        }
    }
}
