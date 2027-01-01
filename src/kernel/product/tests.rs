use super::*;
use crate::level::LevelId;
use crate::term::NameId;

#[test]
fn unaffected_rewrites_charge_only_the_entry() {
    let arena = Arena::default();
    let mut checker = Checker {
        arena: &arena,
        declarations: &Declarations::new(),
        scope: Scope::new(&arena.levels, &[]).unwrap(),
        nodes: Vec::new(),
        loose: Vec::new(),
        ids: HashMap::new(),
        context: Vec::new(),
        remaining: 2,
    };
    let inner = checker.intern(Node::Var(0));
    let outer = checker.intern(Node::Var(1));
    let open = checker.intern(Node::Lam(inner, outer));
    assert_eq!(checker.rewrite(open, Edit::Lift(0), 0, 1), Ok(open));
    assert_eq!(
        checker.rewrite(open, Edit::Substitute(inner), 1, 1),
        Ok(open)
    );
    assert_eq!(checker.rewrite(open, Edit::Lift(0), 0, 1), Err(LIMIT));

    checker.remaining = 20;
    assert_eq!(checker.rewrite(open, Edit::Lift(1), 0, 1), Err(LIMIT));
    let lifted = checker.rewrite(open, Edit::Lift(1), 0, DEPTH).unwrap();
    let shifted = checker.intern(Node::Var(2));
    assert_eq!(checker.nodes[lifted], Node::Lam(outer, shifted));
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
