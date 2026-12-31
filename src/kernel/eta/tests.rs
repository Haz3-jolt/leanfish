use super::*;
use crate::CheckError::Unsupported;
use crate::level::{Level, LevelId};
use crate::term::{Arena, Expr, ExprId, NameId};

#[derive(Default)]
struct Premises {
    arena: Arena,
    nodes: Vec<Expr>,
    types: Vec<(ExprId, ExprId)>,
    comparisons: Vec<Option<ExprId>>,
}

impl Premises {
    fn term(&mut self, expr: Expr) -> ExprId {
        if let Some(index) = self.nodes.iter().position(|node| *node == expr) {
            return self.arena.resolve(index as u32).unwrap();
        }
        let id = self
            .arena
            .push(self.nodes.len() as u32, expr.clone())
            .unwrap();
        self.nodes.push(expr);
        id
    }
}

impl Conversion for Premises {
    fn view(&self, term: ExprId) -> Expr {
        self.arena.get(term).clone()
    }

    fn intern(&mut self, expr: Expr) -> Result<ExprId, CheckError> {
        Ok(self.term(expr))
    }

    fn infer_pi(&mut self, term: ExprId) -> Result<Option<(ExprId, ExprId)>, CheckError> {
        let (_, ty) = self
            .types
            .iter()
            .find(|(key, _)| *key == term)
            .ok_or(Unsupported("missing typing premise"))?;
        Ok(match self.view(*ty) {
            Expr::Pi { domain, body } => Some((domain, body)),
            _ => None,
        })
    }

    fn convertible(
        &mut self,
        left: ExprId,
        right: ExprId,
        under: Option<ExprId>,
    ) -> Result<bool, CheckError> {
        self.comparisons.push(under);
        Ok(left == right)
    }
}

#[test]
fn plain_and_dependent_both_orientations() {
    let mut ctx = Premises::default();
    let prop = ctx.term(Expr::Sort(LevelId::ZERO));
    let fresh = ctx.term(Expr::BVar(0));
    let lifted = ctx.term(Expr::BVar(1));
    let family = ctx.term(Expr::BVar(2));
    let alpha = ctx.term(Expr::BVar(3));
    let dependent = ctx.term(Expr::App {
        function: family,
        argument: fresh,
    });
    let body = ctx.term(Expr::App {
        function: lifted,
        argument: fresh,
    });
    for (domain, codomain) in [(prop, prop), (alpha, dependent)] {
        let lambda = ctx.term(Expr::Lam { domain, body });
        let pi = ctx.term(Expr::Pi {
            domain,
            body: codomain,
        });
        ctx.types = vec![(lambda, pi), (fresh, pi)];
        for (left, right) in [(lambda, fresh), (fresh, lambda)] {
            ctx.comparisons.clear();
            assert_eq!(function_eta(&mut ctx, left, right), Ok(true));
            assert_eq!(ctx.comparisons, [None, Some(domain), Some(domain)]);
        }
        assert_eq!(function_eta(&mut ctx, lambda, lambda), Ok(false));
        assert_eq!(function_eta(&mut ctx, fresh, fresh), Ok(false));
    }
}

#[test]
fn outer_argument_is_not_the_fresh_variable() {
    let mut ctx = Premises::default();
    let domain = ctx.term(Expr::Sort(LevelId::ZERO));
    let pi = ctx.term(Expr::Pi {
        domain,
        body: domain,
    });
    let zero = ctx.term(Expr::BVar(0));
    let one = ctx.term(Expr::BVar(1));
    let two = ctx.term(Expr::BVar(2));
    let outer = ctx.term(Expr::App {
        function: one,
        argument: zero,
    });
    for (argument, expected) in [(one, true), (zero, false)] {
        let function = ctx.term(Expr::App {
            function: two,
            argument,
        });
        let body = ctx.term(Expr::App {
            function,
            argument: zero,
        });
        let lambda = ctx.term(Expr::Lam { domain, body });
        ctx.types = vec![(outer, pi), (lambda, pi)];
        assert_eq!(function_eta(&mut ctx, lambda, outer), Ok(expected));
    }
}

#[test]
fn composition_is_not_eta() {
    let mut ctx = Premises::default();
    let domain = ctx.term(Expr::Sort(LevelId::ZERO));
    let pi = ctx.term(Expr::Pi {
        domain,
        body: domain,
    });
    let neutral = ctx.term(Expr::BVar(0));
    let function = ctx.term(Expr::BVar(1));
    let outer = ctx.term(Expr::BVar(2));
    let argument = ctx.term(Expr::App {
        function: outer,
        argument: neutral,
    });
    let body = ctx.term(Expr::App { function, argument });
    let lambda = ctx.term(Expr::Lam { domain, body });
    ctx.types = vec![(lambda, pi), (neutral, pi)];
    assert_eq!(function_eta(&mut ctx, lambda, neutral), Ok(false));
}

#[test]
fn missing_or_incompatible_types_cannot_authorize_eta() {
    let mut ctx = Premises::default();
    let domain = ctx.term(Expr::Sort(LevelId::ZERO));
    let other = ctx.term(Expr::BVar(1));
    let neutral = ctx.term(Expr::BVar(0));
    let body = ctx.term(Expr::App {
        function: other,
        argument: neutral,
    });
    let lambda = ctx.term(Expr::Lam { domain, body });
    let pi = ctx.term(Expr::Pi {
        domain,
        body: domain,
    });
    ctx.types.push((lambda, pi));
    assert!(matches!(
        function_eta(&mut ctx, lambda, neutral),
        Err(Unsupported(_))
    ));
    let different_domain = ctx.term(Expr::Pi {
        domain: other,
        body: domain,
    });
    let different_body = ctx.term(Expr::Pi {
        domain,
        body: neutral,
    });
    for ty in [domain, different_domain, different_body] {
        ctx.types = vec![(lambda, pi), (neutral, ty)];
        assert_eq!(function_eta(&mut ctx, lambda, neutral), Ok(false));
    }
}

#[test]
fn weakening_preserves_constant_universe_arguments() {
    let mut ctx = Premises::default();
    let param = ctx.arena.levels.push(1, Level::Param(NameId(1))).unwrap();
    let constant = |levels: [LevelId; 2]| Expr::Const {
        name: NameId(2),
        levels: Box::new(levels),
    };
    let original = ctx.term(constant([param, LevelId::ZERO]));
    let swapped = ctx.term(constant([LevelId::ZERO, param]));
    let zero = ctx.term(Expr::BVar(0));
    let one = ctx.term(Expr::BVar(1));
    let application = ctx.term(Expr::App {
        function: original,
        argument: zero,
    });
    let lifted = lift(&mut ctx, application, 0, &mut 3).unwrap();
    let applied_to_one = |function| Expr::App {
        function,
        argument: one,
    };
    assert_eq!(ctx.view(lifted), applied_to_one(original));
    assert_ne!(ctx.view(lifted), applied_to_one(swapped));
}

#[test]
fn weakening_respects_nested_scopes_and_limits() {
    let mut ctx = Premises::default();
    let zero = ctx.term(Expr::BVar(0));
    let one = ctx.term(Expr::BVar(1));
    let two = ctx.term(Expr::BVar(2));
    let three = ctx.term(Expr::BVar(3));
    let body = ctx.term(Expr::App {
        function: two,
        argument: zero,
    });
    let lambda = ctx.term(Expr::Lam { domain: one, body });
    let pi = ctx.term(Expr::Pi {
        domain: zero,
        body: lambda,
    });
    let renamed = ctx.term(Expr::App {
        function: three,
        argument: zero,
    });
    let inner = ctx.term(Expr::Lam {
        domain: two,
        body: renamed,
    });
    let expected = ctx.term(Expr::Pi {
        domain: one,
        body: inner,
    });
    assert_eq!(lift(&mut ctx, pi, 0, &mut 7), Ok(expected));
    assert!(matches!(lift(&mut ctx, pi, 0, &mut 6), Err(Unsupported(_))));
    let argument = ctx.term(Expr::Let {
        ty: one,
        value: zero,
        body: zero,
    });
    let application = ctx.term(Expr::App {
        function: two,
        argument,
    });
    assert_eq!(
        lift(&mut ctx, application, 0, &mut 128),
        Err(Unsupported("eta lift of let"))
    );
    let overflow = ctx.term(Expr::BVar(usize::MAX));
    assert!(matches!(
        lift(&mut ctx, overflow, 0, &mut 1),
        Err(Unsupported(_))
    ));
}
