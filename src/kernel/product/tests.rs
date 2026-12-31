use super::*;
use crate::level::LevelId;
use crate::term::NameId;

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
