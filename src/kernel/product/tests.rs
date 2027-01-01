use super::*;
use crate::level::LevelId;
use crate::term::NameId;

fn checker<'a>(arena: &'a Arena, declarations: &'a Declarations) -> Checker<'a> {
    Checker {
        arena,
        declarations,
        scope: Scope::new(&arena.levels, &[]).unwrap(),
        nodes: Vec::new(),
        loose: Vec::new(),
        ids: HashMap::new(),
        rewrites: HashMap::new(),
        context: Vec::new(),
        remaining: 100_000,
    }
}

#[test]
fn unaffected_rewrites_charge_only_the_entry() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = checker(&arena, &declarations);
    let inner = checker.intern(Node::Var(0));
    let outer = checker.intern(Node::Var(1));
    let open = checker.intern(Node::Lam(inner, outer));
    checker.remaining = 2;
    assert_eq!(checker.rewrite(open, Edit::Lift(0), 0, 1), Ok(open));
    assert_eq!(
        checker.rewrite(open, Edit::Substitute(inner), 1, 1),
        Ok(open)
    );
    assert_eq!(checker.rewrite(open, Edit::Lift(0), 0, 1), Err(LIMIT));

    checker.remaining = 1000;
    assert_eq!(checker.rewrite(open, Edit::Lift(0), 0, 0), Err(LIMIT));
    let lifted = checker.rewrite(open, Edit::Lift(1), 0, DEPTH).unwrap();
    let shifted = checker.intern(Node::Var(2));
    assert_eq!(checker.nodes[lifted], Node::Lam(outer, shifted));
    assert_eq!(checker.rewrite(open, Edit::Lift(1), 0, 1), Err(LIMIT));
    let huge = checker.intern(Node::Var(usize::MAX));
    assert_eq!(checker.rewrite(huge, Edit::Lift(1), 0, DEPTH), Err(LIMIT));
    let prop = checker.intern(Node::Sort(0));
    let mut deep = huge;
    for _ in 0..=u8::MAX {
        deep = checker.intern(Node::Pi(prop, deep));
    }
    assert_eq!(checker.rewrite(deep, Edit::Lift(1), 0, DEPTH), Err(LIMIT));
}

#[test]
fn rewrite_hits_require_the_same_root_edit_and_fuel() {
    let arena = Arena::default();
    let declarations = Declarations::new();
    let mut checker = checker(&arena, &declarations);
    let inner = checker.intern(Node::Var(0));
    let outer = checker.intern(Node::Var(1));
    let pair = checker.intern(Node::App(inner, outer));
    let edit = Edit::Substitute(outer);
    checker.remaining = 2;
    assert_eq!(checker.rewrite(pair, edit, 0, DEPTH), Err(LIMIT));
    assert!(checker.rewrites.is_empty());
    checker.remaining = 100;
    let result = checker.rewrite(pair, edit, 0, DEPTH).unwrap();
    assert_eq!(checker.nodes[result], Node::App(outer, inner));
    let shifted = checker.intern(Node::Var(2));
    for (operation, cutoff, expected) in [
        (Edit::Substitute(inner), 0, Node::App(inner, inner)),
        (edit, 1, Node::App(inner, shifted)),
        (Edit::Lift(1), 0, Node::App(outer, shifted)),
    ] {
        let changed = checker.rewrite(pair, operation, cutoff, DEPTH).unwrap();
        assert_eq!(checker.nodes[changed], expected);
    }
    assert_eq!(checker.rewrite(pair, edit, 0, 2), Err(LIMIT));
    checker.remaining = 1;
    assert_eq!(checker.rewrite(pair, edit, 0, DEPTH), Ok(result));
    assert_eq!(checker.rewrite(pair, edit, 0, DEPTH), Err(LIMIT));
}

#[test]
fn repeated_substitution_rechecks_the_argument_in_context() {
    let mut arena = Arena::default();
    let argument = arena.push(0, Expr::BVar(0)).unwrap();
    let function = arena.push(1, Expr::BVar(1)).unwrap();
    let application = arena.push(2, Expr::App { function, argument }).unwrap();
    let declarations = Declarations::new();
    let mut checker = checker(&arena, &declarations);
    let prop = checker.intern(Node::Sort(0));
    let inner = checker.intern(Node::Var(0));
    let outer = checker.intern(Node::Var(1));
    let body = checker.intern(Node::Pi(inner, outer));
    let identity = checker.intern(Node::Pi(prop, body));
    checker.context.extend([identity, prop]);
    let cold = checker.remaining;
    let first = checker.infer(application, DEPTH).unwrap();
    assert_eq!(first.1, body);
    assert_eq!(cold - checker.remaining, 10);
    let before = checker.remaining;
    assert_eq!(checker.infer(application, DEPTH), Ok(first));
    assert_eq!(before - checker.remaining, 6);
    checker.context[1] = identity;
    assert_eq!(
        checker.infer(application, DEPTH),
        Err(Invalid("product type mismatch"))
    );
    checker.context.pop();
    assert_eq!(
        checker.infer(application, DEPTH),
        Err(Invalid("unbound variable"))
    );
}

#[test]
fn definition_mode_still_checks_the_entire_type() {
    let mut arena = Arena::default();
    let prop = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let variable = arena.push(1, Expr::BVar(0)).unwrap();
    let arrow = arena
        .push(
            2,
            Expr::Pi {
                domain: prop,
                body: prop,
            },
        )
        .unwrap();
    let ty = arena
        .push(
            3,
            Expr::Pi {
                domain: arrow,
                body: arrow,
            },
        )
        .unwrap();
    let value = arena
        .push(
            4,
            Expr::Lam {
                domain: arrow,
                body: variable,
            },
        )
        .unwrap();
    let mut declaration = Theorem {
        name: NameId(1),
        params: Vec::new(),
        ty,
        value,
    };
    let declarations = Declarations::new();
    check(&arena, &declaration, &declarations, false).unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, true),
        Err(Invalid("expected a proposition"))
    );
    declaration.ty = arena
        .push(
            5,
            Expr::Pi {
                domain: arrow,
                body: prop,
            },
        )
        .unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, false),
        Err(Invalid("product type mismatch"))
    );
    declaration.value = arena
        .push(
            6,
            Expr::Const {
                name: NameId(2),
                levels: Box::new([]),
            },
        )
        .unwrap();
    assert_eq!(
        check(&arena, &declaration, &declarations, false),
        Err(Invalid("unknown constant"))
    );
}
