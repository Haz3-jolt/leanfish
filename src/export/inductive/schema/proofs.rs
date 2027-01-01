use super::*;
use crate::term::model_expr_id as id;

#[kani::proof]
#[kani::unwind(9)]
fn prefix_application() {
    let indices: [usize; 2] = kani::any();
    let names: [u32; 2] = kani::any();
    let extra_level: bool = kani::any();
    let constant = |name, levels| Expr::Const {
        name: NameId(name),
        levels,
    };
    let application = |function, argument| Expr::App {
        function: id(function),
        argument: id(argument),
    };
    let levels: Box<[LevelId]> = if extra_level {
        Box::new([LevelId::ZERO])
    } else {
        Box::new([])
    };
    let arena = Arena::model(vec![
        Expr::BVar(indices[0]),
        constant(names[0], Box::new([])),
        application(0, 1),
        Expr::BVar(indices[1]),
        constant(names[1], levels),
        application(3, 4),
        Expr::Sort(LevelId::ZERO),
        Expr::Sort(LevelId::ZERO),
    ]);
    assert!(Prefix::same_domain(&arena, id(6), id(7)));
    assert!(!Prefix::same_domain(&arena, id(6), id(0)));
    let matched = Prefix::same_domain(&arena, id(2), id(5));
    assert_eq!(
        matched,
        indices[0] == indices[1] && names[0] == names[1] && !extra_level
    );
    kani::cover!(matched);
    kani::cover!(!matched && indices[0] == indices[1] && names[0] != names[1] && !extra_level);

    let binding = || Expr::Let {
        ty: id(0),
        value: id(1),
        body: id(1),
    };
    let lets = Arena::model(vec![
        Expr::Sort(LevelId::ZERO),
        Expr::BVar(indices[0]),
        binding(),
        binding(),
        application(1, 2),
        application(1, 3),
    ]);
    assert!(Prefix::same_domain(&lets, id(2), id(2)));
    assert!(!Prefix::same_domain(&lets, id(2), id(3)));
    assert!(!Prefix::same_domain(&lets, id(4), id(5)));
}

#[kani::proof]
#[kani::unwind(5)]
fn structure_formation() {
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
    let read = |index: ExprId| Ok(nodes[index.index() as usize]);
    let (parameters, result) = telescope(id(3), false, read).unwrap();
    let (domains, output) = telescope(id(9), false, read).unwrap();
    let formed = parameters == [id(0)]
        && domains == [id(1), id(4), id(5)]
        && output == id(6)
        && read(result) == Ok(&Expr::Sort(levels[rank]))
        && read(parameters[0]) == read(domains[0])
        && rank > 0
        && domains[1..].iter().enumerate().all(|(lift, &field)| {
            let Expr::BVar(index) = *read(field).unwrap() else {
                return false;
            };
            let context = [Some(2), None];
            let Ok((Some(sort), _)) = crate::kernel::product::binding(&context[..=lift], index)
            else {
                return false;
            };
            super::super::formation::field_universe(false, sort, rank, crate::level::bounded_leq)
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
    use crate::export::recursive::at_slot;
    use Expr::BVar;
    let names: [u8; 5] = kani::any();
    let vars: [usize; 16] = kani::any();
    let swapped: bool = kani::any();
    let wrong_parameter: bool = kani::any();
    let mut levels = crate::level::Levels::default();
    let mut parameter = |index, name: u8| {
        let level = levels
            .push(index, Level::Param(NameId(name.max(1).into())))
            .unwrap();
        if name == 0 { LevelId::ZERO } else { level }
    };
    let target = parameter(1, names[2]);
    let family = parameter(2, names[1]);
    let constructor = parameter(3, names[4]);
    let mut arena = Arena::model(vec![BVar(vars[13]), BVar(vars[14]), BVar(vars[15])]);
    arena.levels = levels;
    let terms = Terms::new(&arena);
    let minor = first_minor(1, 1);
    let prefix = minor + 1;
    let (head, arguments): (_, &[ExprId]) = if swapped {
        (id(2), &[id(0)])
    } else {
        (id(0), &[id(1), id(2)])
    };
    let annotation = if wrong_parameter {
        LevelId::ZERO
    } else {
        family
    };
    let accepted = annotation == family
        && terms
            .instance(NameId(names[0].into()), &[family], NameId(1), &[NameId(3)])
            .is_ok()
        && terms
            .instance(
                NameId(names[3].into()),
                &[constructor],
                NameId(2),
                &[NameId(3)],
            )
            .is_ok()
        && at_slot(vars[0], 0, 3)
        && at_slot(vars[1], 0, 1)
        && terms.levels(&[target], &[NameId(4)]).is_ok()
        && relocated(0, 0, &[0], minor) == Some(vars[2])
        && relocated(1, 0, &[0, minor], minor + 1) == Some(vars[3])
        && at_slot(vars[4], 1, minor + 2)
        && at_slot(vars[5], 0, minor + 2)
        && at_slot(vars[6], minor, minor + 2)
        && at_slot(vars[7], minor + 1, minor + 2)
        && at_slot(vars[8], 0, prefix)
        && at_slot(vars[9], 1, prefix + 1)
        && at_slot(vars[10], prefix, prefix + 1)
        && relocated(0, 0, &[0], prefix) == Some(vars[11])
        && relocated(1, 0, &[0, prefix], prefix + 1) == Some(vars[12])
        && terms
            .rule_application(head, arguments, minor, prefix, prefix + 2)
            .is_ok_and(|calls| calls.is_empty());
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
