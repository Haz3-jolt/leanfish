use super::*;
use crate::export::Decoder;
use serde_json::{Value, json};

fn checked(input: &str) -> (Arena, Declarations, Decoder<&[u8]>) {
    let mut decoder = Decoder::new(input.as_bytes());
    let mut declarations = Declarations::new();
    let mut arena = Arena::default();
    crate::check_into(
        &mut decoder,
        &mut Default::default(),
        &mut declarations,
        &mut arena,
    )
    .unwrap();
    (arena, declarations, decoder)
}

fn input() -> String {
    std::fs::read_to_string(std::env::var("WIDTH_EXPORT").unwrap()).unwrap()
}

#[test]
fn width_conversion() {
    let input = input();
    let (mut arena, declarations, decoder) = checked(&input);
    let name = |path: &str| {
        path.split('.').fold(NameId(0), |parent, part| {
            decoder.child(parent, part).unwrap()
        })
    };
    let nat = name("Nat");
    let zero = name("Nat.zero");
    let succ = name("Nat.succ");
    let literal = |checker: &mut Checker<'_>, digits: &str| {
        checker
            .literal(nat, zero, succ, digits.as_bytes().to_vec())
            .unwrap()
    };
    let pow = name("Nat.pow");
    assert_eq!(arena.powers.power, Some(pow));
    for enabled in [false, true] {
        arena.powers.power = enabled.then_some(pow);
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let of_nat = checker.monomorphic(name("BitVec.ofNatLT"));
        let width = literal(&mut checker, "32");
        let number = literal(&mut checker, "0");
        let specialized = checker.intern(Node::App(of_nat, width));
        let partial = checker.intern(Node::App(specialized, number));
        let Node::Pi(predicate, _) = checker.type_head(partial, DEPTH).unwrap() else {
            panic!()
        };
        let Node::App(_, bound) = checker.nodes[predicate] else {
            panic!()
        };
        let size = checker.monomorphic(name("UInt32.size"));
        let before = checker.remaining;
        let result = checker.defeq(size, bound, DEPTH);
        println!(
            "width enabled={enabled}: {result:?}, work={}",
            before - checker.remaining
        );
        if enabled {
            assert_eq!(result, Ok(true));
            let wrong = literal(&mut checker, "4294967297");
            assert_eq!(checker.defeq(wrong, bound, DEPTH), Ok(false));
        } else {
            assert!(matches!(result, Err(Unsupported(_))));
        }
    }
    for (base, exponent, expected) in [
        ("0", "0", "1"),
        ("2", "32", "4294967296"),
        ("3", "40", "12157665459056928801"),
    ] {
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let args = [literal(&mut checker, base), literal(&mut checker, exponent)];
        let expected = literal(&mut checker, expected);
        let head = checker.monomorphic(pow);
        let Node::Const(_, levels) = checker.nodes[head] else {
            panic!()
        };
        let before = checker.remaining;
        assert_eq!(
            checker.reduce_power(pow, levels, &args, DEPTH),
            Ok(Some(expected))
        );
        println!("{base}^{exponent}: work={}", before - checker.remaining);
    }
    let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
    let head = checker.monomorphic(pow);
    let Node::Const(_, levels) = checker.nodes[head] else {
        panic!()
    };
    let open = checker.intern(Node::Var(0));
    let two = literal(&mut checker, "2");
    let large = literal(&mut checker, "8388610");
    let overflow = literal(&mut checker, "64");
    let too_wide = literal(&mut checker, "18446744073709551616");
    let snapshot = |checker: &Checker<'_>| {
        (
            checker.nodes.len(),
            checker.digits.len(),
            checker.context.capacity(),
            checker.remaining,
        )
    };
    let before = snapshot(&checker);
    for args in [
        [open, two],
        [two, open],
        [two, large],
        [two, overflow],
        [too_wide, two],
    ] {
        assert_eq!(checker.reduce_power(pow, levels, &args, DEPTH), Ok(None));
        assert_eq!(snapshot(&checker), before);
    }
    checker.remaining = 50;
    assert!(matches!(
        checker.reduce_power(pow, levels, &[two, two], DEPTH),
        Err(Unsupported(_))
    ));
    assert!(checker.context.is_empty());
    assert!(!checker.validating);
}

#[test]
fn forged_definitions_are_not_native() {
    let input = input();
    let (arena, declarations, decoder) = checked(&input);
    let nat = decoder.child(NameId(0), "Nat").unwrap();
    let zero = decoder.child(nat, "zero").unwrap();
    let succ = decoder.child(nat, "succ").unwrap();
    let pow = arena.powers.power.unwrap();
    let mul = arena.powers.mul.unwrap();
    let add = arena.powers.add.unwrap();
    let Expr::Lam { body: inner, .. } = arena.get(declarations[&add].body.unwrap()) else {
        panic!()
    };
    for target in [pow, mul, add, decoder.child(pow, "_f").unwrap()] {
        let mut forged = String::new();
        let mut changed = false;
        let mut variable = None;
        for line in input.lines() {
            let mut record: Value = serde_json::from_str(line).unwrap();
            if record["bvar"] == 0 {
                variable = Some(record["ie"].clone());
            }
            if target == pow || target == mul {
                if record["def"]["name"] == target.0 {
                    let replacement = if target == pow { mul } else { add };
                    record["def"]["value"] =
                        json!(declarations[&replacement].body.unwrap().index());
                    changed = true;
                }
            } else if target == add {
                if record["ie"] == inner.index() {
                    record["lam"]["body"] = variable.take().unwrap();
                    changed = true;
                }
            } else if record["const"]["name"] == mul.0 {
                record["const"]["name"] = json!(add.0);
                changed = true;
            }
            forged.push_str(&record.to_string());
            forged.push('\n');
            if record["def"]["name"] == pow.0 {
                break;
            }
        }
        assert!(changed);
        let (arena, declarations, _) = checked(&forged);
        assert_eq!(arena.powers.power, Some(pow));
        assert_eq!(arena.powers.mul, Some(mul));
        assert_eq!(arena.powers.add, Some(add));
        let mut checker = Checker::new(&arena, &declarations, &[]).unwrap();
        let head = checker.monomorphic(pow);
        let Node::Const(_, levels) = checker.nodes[head] else {
            panic!()
        };
        let two = checker.literal(nat, zero, succ, b"2".to_vec()).unwrap();
        let one = checker.literal(nat, zero, succ, b"1".to_vec()).unwrap();
        let (index, actual, wrong) = if target == pow {
            let nothing = checker.literal(nat, zero, succ, b"0".to_vec()).unwrap();
            (nothing, nothing, one)
        } else if target == add {
            (one, one, two)
        } else {
            let three = checker.literal(nat, zero, succ, b"3".to_vec()).unwrap();
            (one, three, two)
        };
        assert_eq!(
            checker.reduce_power(pow, levels, &[two, index], DEPTH),
            Ok(None)
        );
        assert!(checker.context.is_empty());
        assert!(!checker.validating);
        let partial = checker.intern(Node::App(head, two));
        let term = checker.intern(Node::App(partial, index));
        assert_eq!(checker.defeq(term, actual, DEPTH), Ok(true));
        assert_eq!(checker.defeq(term, wrong, DEPTH), Ok(false));
    }
}
