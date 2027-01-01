use super::*;

#[kani::proof]
#[kani::unwind(8)]
fn natural_identity() {
    let mut arena = Arena::default();
    let one = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let type_one: bool = kani::any();
    let level = if type_one { one } else { LevelId::ZERO };
    let sort = arena.push(0, Expr::Sort(level)).unwrap();
    let targets: [NameId; 3] = kani::any();
    let mut constant = |index, name| {
        arena
            .push(
                index,
                Expr::Const {
                    name,
                    levels: Box::new([]),
                },
            )
            .unwrap()
    };
    let zero = constant(1, targets[0]);
    let domain = constant(2, targets[1]);
    let body = constant(3, targets[2]);
    let succ = arena.push(4, Expr::Pi { domain, body }).unwrap();
    let direct: bool = kani::any();
    let polymorphic: bool = kani::any();
    let signature = |name, ty| Signature {
        name: NameId(name),
        params: vec![],
        ty,
        identity_domain: None,
        recursor: None,
    };
    let mut family = signature(1, sort);
    if polymorphic {
        family.params.push(NameId(5));
    }
    let mut rec = signature(4, sort);
    rec.recursor = direct.then_some(Recursor::Direct);
    let group = CheckedGroup(vec![family, signature(2, zero), signature(3, succ), rec]);
    let canonical: [Option<NameId>; 3] = kani::any();
    let found = group.recognize_nat(&arena, |parent, text| match (parent.0, text) {
        (0, "Nat") => canonical[0],
        (1, "zero") => canonical[1],
        (1, "succ") => canonical[2],
        _ => None,
    });
    let names = [NameId(1), NameId(2), NameId(3)];
    let exact = type_one
        && !polymorphic
        && direct
        && targets == [NameId(1); 3]
        && canonical == names.map(Some);
    assert_eq!(found.map(|nat| nat.constants()), exact.then_some(names));
    kani::cover!(exact);
    kani::cover!(!exact && canonical == names.map(Some) && targets[1] != NameId(1));
}

#[kani::proof]
#[kani::unwind(4)]
fn structure_formation() {
    use crate::term::{model_expr_id as id, model_index};
    let indices: [usize; 2] = kani::any();
    let annotation: usize = kani::any();
    let rank: usize = kani::any();
    kani::assume(annotation <= 2 && rank <= 2);
    let mut arena = Arena::default();
    let one = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let two = arena.levels.push(2, Level::Succ(one)).unwrap();
    let levels = [LevelId::ZERO, one, two];
    let pi = |domain, body| Expr::Pi {
        domain: id(domain),
        body: id(body),
    };
    let nodes = [
        &Expr::Sort(two),
        &Expr::Sort(levels[annotation]),
        &Expr::Sort(levels[rank]),
        &pi(0, 2),
        &Expr::BVar(indices[0]),
        &Expr::BVar(indices[1]),
        &Expr::BVar(2),
        &pi(5, 6),
        &pi(4, 7),
        &pi(1, 8),
    ];
    let read = |index| nodes[model_index(index)];
    let formed = formation::telescope(read, id(3), id(9)).is_ok_and(|telescope| {
        telescope.parameters == [id(0)]
            && telescope.fields == [id(4), id(5)]
            && telescope.output == id(6)
            && telescope.result == levels[rank]
            && telescope
                .check_sorts(
                    &mut (),
                    rank,
                    1,
                    |_, id, lift| match *read(id) {
                        Expr::BVar(index) => {
                            schema::parameter_sort(&[2], index, lift).ok_or(formation::OUTSIDE)
                        }
                        _ => Err(formation::OUTSIDE),
                    },
                    |_, domains, body| Ok(if body == 0 { 0 } else { domains[0].max(body) }),
                )
                .is_ok()
    });
    let ordered = matches!(indices, [0, 1]);
    assert_eq!(formed, annotation == 2 && rank == 2 && ordered);
    kani::cover!(formed);
    kani::cover!(annotation == 2 && rank == 1 && ordered && !formed);
    kani::cover!(annotation == 2 && rank == 2 && matches!(indices, [0, 0]) && !formed);
}

#[kani::proof]
#[kani::unwind(4)]
fn structure_rule() {
    use Node::*;
    let names: [u8; 5] = kani::any();
    let vars: [usize; 16] = kani::any();
    let swapped: bool = kani::any();
    let wrong_parameter: bool = kani::any();
    let mut arena = Arena::default();
    let level = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let schema = Schema {
        family: 1u8,
        constructor: 2,
        target: 4,
        parameters: &[16],
        fields: &[17, 18],
    };
    let family = schema::constant(names[0], &[3], &[names[1]], Ok);
    let constructor = schema::constant(names[3], &[3], &[names[4]], Ok);
    let nodes = [
        Sort(3),
        Var(0),
        Var(1),
        Sort(names[2]),
        App(42, 0),
        App(42, 1),
        Pi(21, 19),
        App(43, 5),
        App(23, 6),
        App(24, 7),
        App(4, 25),
        Pi(3, 26),
        Pi(2, 27),
        App(42, 8),
        App(9, 10),
        Pi(29, 30),
        Pi(28, 31),
        Pi(22, 32),
        Pi(44, 33),
        App(13, 14),
        if swapped { App(15, 35) } else { App(35, 15) },
        Lam(12, 36),
        Lam(11, 37),
        Lam(28, 38),
        Lam(22, 39),
        Lam(44, 40),
    ];
    let read = |id: usize| match id {
        0..16 => Ok(Var(vars[id])),
        42 => family,
        43 => constructor,
        44 => Ok(Sort(if wrong_parameter { 0 } else { 3 })),
        _ => Ok(nodes[id - 16]),
    };
    let expr = |id| match read(id)? {
        Var(index) => Ok(Expr::BVar(index)),
        Sort(3) => Ok(Expr::Sort(level)),
        Sort(_) => Ok(Expr::Sort(LevelId::ZERO)),
        _ => Err(Mismatch::Conversion),
    };
    let accepted = schema.instance(&read, 20, schema.family, 2).is_ok()
        && schema
            .elimination(
                &read,
                |left, right, lift| annotation(&arena, &expr(left)?, &expr(right)?, lift),
                34,
                41,
            )
            .is_ok();
    let valid = !wrong_parameter && matches!(names, [1, 3, 4, 2, 3]);
    let ordered = matches!(vars, [2, 0, 1, 2, 2, 3, 1, 0, 2, 2, 0, 2, 3, 2, 1, 0]);
    assert_eq!(accepted, valid && !swapped && ordered);
    kani::cover!(accepted);
    kani::cover!(swapped && valid && ordered && !accepted);
    let wrong_minor = matches!(vars, [2, 0, 1, 1, 2, 3, 1, 0, 2, 2, 0, 2, 3, 2, 1, 0]);
    let wrong_rule = matches!(vars, [2, 0, 1, 2, 2, 3, 1, 0, 2, 2, 0, 2, 2, 2, 1, 0]);
    kani::cover!(valid && !swapped && wrong_minor && !accepted);
    kani::cover!(valid && !swapped && wrong_rule && !accepted);
}
