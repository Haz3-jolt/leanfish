#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Domain {
    Motive,
    Minor(usize, u32),
}

pub fn elimination(prop: bool, count: usize, large: bool, levels: usize, rules: usize) -> bool {
    let unrestricted = !prop || count == 0;
    large == unrestricted
        && levels == usize::from(unrestricted)
        && rules == if unrestricted { count } else { 0 }
}

pub fn prefix<Id>(
    root: Id,
    constructors: &[u32],
    mut step: impl FnMut(Id) -> Option<(Domain, Id)>,
) -> Option<Id> {
    let (Domain::Motive, mut body) = step(root)? else {
        return None;
    };
    for (index, &ctor) in constructors.iter().enumerate() {
        let (domain, next) = step(body)?;
        if domain != Domain::Minor(index, ctor) {
            return None;
        }
        body = next;
    }
    Some(body)
}

pub fn selects(count: usize, tag: usize, index: usize) -> bool {
    tag < count && index == count - tag - 1
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn enumeration_telescope() {
    let names: [u32; 3] = kani::any();
    let domains: [Option<Domain>; 4] = kani::any();
    let length: usize = kani::any();
    kani::assume(length == 0 || length == 2 || length == 3);
    let actual = prefix(0usize, &names[..length], |index| {
        Some((domains[index]?, index + 1))
    });
    let motive = domains[0] == Some(Domain::Motive);
    let first_two = domains[1] == Some(Domain::Minor(0, names[0]))
        && domains[2] == Some(Domain::Minor(1, names[1]));
    let third = domains[3] == Some(Domain::Minor(2, names[2]));
    let valid = motive && (length == 0 || (first_two && (length == 2 || third)));
    assert_eq!(actual, valid.then_some(length + 1));
    kani::cover!(actual == Some(1));
    kani::cover!(actual == Some(4));
    kani::cover!(length == 2 && motive && !first_two && actual.is_none());
}

#[cfg(kani)]
#[kani::proof]
fn enumeration_elimination() {
    let prop: bool = kani::any();
    let count: usize = kani::any();
    kani::assume(count != 1);
    let large: bool = kani::any();
    let levels: usize = kani::any();
    let rules: usize = kani::any();
    let valid = match (count, prop) {
        (0, _) => large && levels == 1 && rules == 0,
        (_, true) => !large && levels == 0 && rules == 0,
        (_, false) => large && levels == 1 && rules == count,
    };
    assert_eq!(elimination(prop, count, large, levels, rules), valid);
    let tag: usize = kani::any();
    let index: usize = kani::any();
    let selected = selects(count, tag, index);
    assert_eq!(selected, tag as u128 + index as u128 + 1 == count as u128);
    kani::cover!(valid && selected && tag == 1 && count == 3 && !prop);
    kani::cover!(valid && prop && count == 2);
}
