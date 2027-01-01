use super::*;

const LEVEL: NameId = NameId(1);
const EMPTY: Constructor<'static> = Constructor {
    telescope: &[],
    result: &[],
};

#[kani::proof]
#[kani::unwind(3)]
fn prop_elimination_scope() {
    let parameter = kani::any::<bool>();
    let indexed = kani::any::<bool>();
    let fields = kani::any::<usize>();
    let count = kani::any::<usize>();
    kani::assume(fields <= 2 - usize::from(parameter) && count <= 2);
    let first_proof = kani::any::<bool>();
    let second_proof = kani::any::<bool>();
    let first_recursive = kani::any::<bool>();
    let second_recursive = kani::any::<bool>();
    let sort = if kani::any() {
        Sort::Prop
    } else if kani::any() {
        Sort::Param(LEVEL)
    } else {
        Sort::Positive
    };
    let data = if sort == Sort::Param(LEVEL) {
        sort
    } else {
        Sort::Positive
    };
    let binders = [
        Binder {
            sort: Some(Sort::Positive),
            recursive: false,
        },
        Binder {
            sort: Some(if first_proof { Sort::Prop } else { data }),
            recursive: first_recursive,
        },
        Binder {
            sort: Some(if second_proof { Sort::Prop } else { data }),
            recursive: second_recursive,
        },
    ];
    let index = if fields > 0 && kani::any() {
        Argument::Bound(0)
    } else {
        Argument::Compound
    };
    let arguments = [Some(Argument::Bound(fields)), Some(index)];
    let start = usize::from(!parameter);
    let result = &arguments[start..1 + usize::from(indexed)];
    let constructors = [
        Constructor {
            telescope: &binders[start..1 + fields],
            result,
        },
        Constructor {
            telescope: &binders[start..1 + fields],
            result,
        },
    ];
    let family = CheckedFamily {
        sort: Some(sort),
        levels: &[LEVEL],
        parameters: usize::from(parameter),
        indices: usize::from(indexed),
        constructors: Some(&constructors[..count]),
    };
    let allowed = match (sort, count, indexed, fields) {
        (Sort::Positive, ..) | (_, 0, ..) | (Sort::Prop, 1, _, 0) => true,
        (_, 1, false, _) => {
            let first_ok = !first_recursive && (first_proof || sort != Sort::Prop);
            let second_ok = !second_recursive && (second_proof || sort != Sort::Prop);
            fields == 0 || first_ok && (fields == 1 || second_ok)
        }
        _ => false,
    };
    let actual = eligibility(&family).unwrap();
    assert_eq!(actual == MotiveScope::FreshSort, allowed);
    kani::cover!(allowed && sort == Sort::Prop && count == 1 && fields == 1 && parameter);
    kani::cover!(
        !allowed && sort == Sort::Prop && count == 1 && fields == 1 && !first_proof && !indexed
    );
    kani::cover!(!allowed && indexed && index == Argument::Bound(0));
    kani::cover!(!allowed && sort == Sort::Param(LEVEL) && count == 2);
}

#[kani::proof]
#[kani::unwind(3)]
fn prop_motive_matches_scope() {
    let restricted = kani::any::<bool>();
    let family = CheckedFamily {
        sort: Some(Sort::Prop),
        levels: &[LEVEL],
        parameters: 0,
        indices: 0,
        constructors: Some(if restricted { &[EMPTY, EMPTY] } else { &[] }),
    };
    let first = NameId(kani::any());
    let last = NameId(kani::any());
    let levels = [first, last];
    let length: usize = kani::any();
    kani::assume(length <= 2);
    let large = kani::any::<bool>();
    let codomain = if kani::any() {
        Sort::Prop
    } else if kani::any() {
        Sort::Param(NameId(kani::any()))
    } else {
        Sort::Positive
    };
    let view = CheckedRecursorView {
        levels: &levels[..length],
        codomain: Some(codomain),
        has_large_elim: large,
    };
    let allowed = match codomain {
        Sort::Positive => false,
        Sort::Prop => !large && length == 1 && first == LEVEL,
        Sort::Param(name) => {
            !restricted && large && length == 2 && first == name && name.0 > 1 && last == LEVEL
        }
    };
    let actual = check_motive(&family, &view);
    assert_eq!(actual.is_ok(), allowed);
    kani::cover!(allowed && large);
    kani::cover!(allowed && restricted);
    kani::cover!(
        !allowed
            && large
            && restricted
            && length == 2
            && first.0 > 1
            && last == LEVEL
            && codomain == Sort::Param(first)
    );
}
