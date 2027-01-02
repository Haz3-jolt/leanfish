use super::Symbol::*;
use super::*;

#[kani::proof]
#[kani::unwind(7)]
fn prerequisite_gate() {
    let target: Symbol = kani::any();
    let failures: [Option<Failure>; 6] = kani::any();
    let result = prerequisites(target, |name| match failures[name as usize] {
        Some(reason) => Err(reason),
        None => Ok(()),
    });
    let first = failures[Equality as usize]
        .or(failures[Refl as usize])
        .or(failures[Quot as usize]);
    let constructor = first.or(failures[Mk as usize]);
    let expected = match target {
        Equality | Refl => Some(Failure::Unsupported),
        Quot => first,
        Mk => constructor,
        Ind | Lift => constructor.or(failures[target as usize]),
    };
    assert_eq!(result, expected.map_or(Ok(Rule(target)), Err));
    kani::cover!(target == Ind && first.is_none() && constructor == Some(Failure::Forged));
    kani::cover!(target == Lift && result.is_ok());
}

#[kani::proof]
#[kani::unwind(5)]
fn provenance_and_universes() {
    let name: Symbol = kani::any();
    let source: Source = kani::any();
    let params: [u32; 3] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= params.len());
    let result = check_header(name, source, &params[..length]);
    let authentic = matches!(
        (name, source),
        (Equality, Source::CheckedEq)
            | (Refl, Source::CheckedRefl)
            | (Quot, Source::Primitive(Quot))
            | (Mk, Source::Primitive(Mk))
            | (Ind, Source::Primitive(Ind))
            | (Lift, Source::Primitive(Lift))
    );
    let universes = params[0] != 0
        && if name == Lift {
            length == 2 && params[1] != 0 && params[0] != params[1]
        } else {
            length == 1
        };
    assert_eq!(result.is_ok(), authentic && universes);
    assert_eq!(
        result == Err(Failure::Unsupported),
        source == Source::Unchecked
    );
    kani::cover!(name == Mk && result.is_ok());
    kani::cover!(name == Mk && source == Source::Ordinary && universes);
}

#[kani::proof]
#[kani::unwind(9)]
fn computation() {
    let rule = Rule(kani::any());
    let head: Symbol = kani::any();
    let constructor: Symbol = kani::any();
    let args: [u32; 7] = kani::any();
    let fields: [u32; 4] = kani::any();
    let levels: [u32; 3] = kani::any();
    let inst: [u32; 2] = kani::any();
    let argc: usize = kani::any();
    let fieldc: usize = kani::any();
    let us: usize = kani::any();
    let vs: usize = kani::any();
    kani::assume(argc <= 7 && fieldc <= 4 && us <= 3 && vs <= 2);
    let call = Spine {
        head,
        levels: &levels[..us],
        args: &args[..argc],
    };
    let ready: bool = kani::any();
    let result = rule.reduce(call, |major| {
        assert_eq!(major, if head == Ind { args[4] } else { args[5] });
        ready.then_some(Spine {
            head: constructor,
            levels: &inst[..vs],
            args: &fields[..fieldc],
        })
    });
    let saturated = (head == Ind && argc >= 5 && us == 1) || (head == Lift && argc >= 6 && us == 2);
    let matches = constructor == Mk
        && vs == 1
        && fieldc == 3
        && levels[0] == inst[0]
        && args[0] == fields[0]
        && args[1] == fields[1];
    assert_eq!(
        result.is_some(),
        head == rule.0 && saturated && ready && matches
    );
    if let Some((function, value, tail)) = result {
        assert_eq!((function, value), (args[3], fields[2]));
        let consumed = if head == Lift { 6 } else { 5 };
        assert_eq!(tail, &args[consumed..argc]);
        kani::cover!(head == Lift && !tail.is_empty());
        kani::cover!(head == Ind && tail.is_empty());
    }
}
