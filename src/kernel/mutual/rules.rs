#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Level {
    pub parameter: usize,
    pub offset: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Application {
    pub target: usize,
    pub arguments: Vec<usize>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Domain {
    Sort(Level),
    Local(usize),
    Direct(Application),
}

pub fn agrees(
    universes: &[usize],
    parameters: &[Domain],
    sort: Level,
    other_universes: &[usize],
    other_parameters: &[Domain],
    other_sort: Level,
) -> bool {
    sort == other_sort && universes == other_universes && parameters == other_parameters
}

pub fn slot(depth: usize, index: usize) -> Option<usize> {
    (index < depth).then(|| depth - 1 - index)
}

pub fn index_matches(domain: &Domain, actual: &Domain, preceding: &[usize]) -> bool {
    match (domain, actual) {
        (Domain::Sort(expected), Domain::Sort(found)) => found == expected,
        (Domain::Local(position), Domain::Local(found)) => preceding.get(*position) == Some(found),
        _ => false,
    }
}

pub fn uniform(
    owner: usize,
    target: usize,
    parameters: usize,
    indices: usize,
    arguments: &[usize],
) -> bool {
    target == owner
        && arguments.len().checked_sub(parameters) == Some(indices)
        && arguments.iter().take(parameters).copied().eq(0..parameters)
}

pub fn staged<Member, Header, Body, Error>(
    members: &[Member],
    mut header: impl FnMut(&Member, Option<&Header>) -> Result<Header, Error>,
    mut body: impl FnMut(&Member, &[Header]) -> Result<Body, Error>,
) -> Result<(Vec<Header>, Vec<Body>), Error> {
    let mut headers = Vec::new();
    for member in members {
        headers.push(header(member, headers.first())?);
    }
    let mut bodies = Vec::new();
    for member in members {
        bodies.push(body(member, &headers)?);
    }
    Ok((headers, bodies))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(18)]
fn family_agreement() {
    let levels: [usize; 2] = kani::any();
    let other: [usize; 2] = kani::any();
    let sort: Level = kani::any();
    let other_sort: Level = kani::any();
    let domain: Level = kani::any();
    let other_domain: Level = kani::any();
    let slot: usize = kani::any();
    let params = [Domain::Sort(domain), Domain::Local(0)];
    let actual = [Domain::Sort(other_domain), Domain::Local(slot)];
    let count: usize = kani::any();
    kani::assume(count <= 2);
    let ok = agrees(&levels, &params, sort, &other, &actual[..count], other_sort);
    kani::cover!(ok);
    kani::cover!(!ok && count == 2 && domain != other_domain);
    assert_eq!(
        ok,
        levels[0] == other[0]
            && levels[1] == other[1]
            && count == 2
            && slot == 0
            && domain == other_domain
            && sort == other_sort
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn constructor_result() {
    let owner: usize = kani::any();
    let target: usize = kani::any();
    let fields: usize = kani::any();
    kani::assume(fields <= 3);
    let depth = fields + 2;
    let vars: [usize; 3] = kani::any();
    let count: usize = kani::any();
    kani::assume(count <= 3);
    let args = vars.map(|index| slot(depth, index));
    let ok = match args {
        [Some(first), Some(second), Some(index)] => {
            uniform(owner, target, 2, 1, &[first, second, index][..count])
        }
        _ => false,
    };
    kani::cover!(ok && fields == 3);
    kani::cover!(!ok && owner != target && count == 3);
    kani::cover!(!ok && owner == target && count == 3 && vars[1] < fields);
    assert_eq!(
        ok,
        owner == target
            && count == 3
            && vars[0] == fields + 1
            && vars[1] == fields
            && vars[2] < depth
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn instantiated_index() {
    let args: [usize; 2] = kani::any();
    let position: usize = kani::any();
    let found: usize = kani::any();
    let sort: Level = kani::any();
    let other: Level = kani::any();
    let expected = Domain::Local(position);
    let actual = Domain::Local(found);
    let ok = index_matches(&expected, &actual, &args);
    kani::cover!(ok && position == 1 && found != position);
    kani::cover!(!ok && position == 0 && found == position);
    assert_eq!(
        ok,
        (position == 0 && found == args[0]) || (position == 1 && found == args[1])
    );
    assert!(!index_matches(&expected, &Domain::Sort(sort), &args));
    assert!(!index_matches(&Domain::Sort(sort), &actual, &args));
    assert_eq!(
        index_matches(&Domain::Sort(sort), &Domain::Sort(other), &args),
        sort == other
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn complete_batch() {
    let headers: [bool; 2] = kani::any();
    let bodies: [bool; 2] = kani::any();
    let mut visited = 0;
    let result = staged(
        &[0usize, 1],
        |&id, first| {
            assert_eq!(first.is_some(), id == 1);
            headers[id].then_some(id).ok_or(())
        },
        |&id, scope| {
            assert!(headers[0] && headers[1]);
            assert!(matches!(scope, [0, 1]));
            assert_eq!(visited, id);
            visited += 1;
            bodies[id].then_some(id).ok_or(())
        },
    );
    kani::cover!(result.is_ok());
    kani::cover!(result.is_err() && visited == 2);
    assert_eq!(
        result.is_ok(),
        headers[0] && headers[1] && bodies[0] && bodies[1]
    );
    if let Ok((scope, checked)) = result {
        assert!(matches!(scope.as_slice(), [0, 1]));
        assert!(matches!(checked.as_slice(), [0, 1]));
    }
}
