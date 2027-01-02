pub fn split(
    mut root: usize,
    arguments: &mut [usize],
    application: impl Fn(usize) -> Option<(usize, usize)>,
) -> (usize, usize) {
    let mut count = 0;
    while let Some((function, value)) = application(root) {
        if count < arguments.len() {
            arguments[arguments.len() - count - 1] = value;
        }
        count += 1;
        root = function;
    }
    (root, count)
}

pub fn slot(depth: usize, index: usize) -> Option<usize> {
    depth.checked_sub(1)?.checked_sub(index)
}

pub fn uniform_prefix(
    depth: usize,
    parameters: &[usize],
    variable: impl Fn(usize) -> Option<usize>,
) -> Option<bool> {
    for (position, &argument) in parameters.iter().enumerate() {
        if slot(depth, variable(argument)?) != Some(position) {
            return Some(false);
        }
    }
    Some(true)
}

#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Branch {
    Family,
    Pair(usize, usize),
    Other,
}

pub fn occurrences(flags: &mut [bool], node: impl Fn(usize) -> Branch) {
    for id in 0..flags.len() {
        flags[id] = match node(id) {
            Branch::Family => true,
            Branch::Pair(left, right) => flags[left] || flags[right],
            Branch::Other => false,
        };
    }
}

pub fn recursive_index(flags: &[bool], indices: &[usize]) -> bool {
    indices.iter().any(|&id| flags[id])
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(7)]
fn uniform_prefix_at_depth() {
    let variables: [Option<usize>; 4] = kani::any();
    let parameters: usize = kani::any();
    let indices: usize = kani::any();
    let prior: usize = kani::any();
    let length: usize = kani::any();
    kani::assume(parameters <= 2 && indices >= 1 && indices <= 2 && prior <= 8 && length <= 5);
    let arity = parameters + indices;
    let mut args = [0; 4];
    let (head, count) = split(length, &mut args[..arity], |id| {
        id.checked_sub(1).map(|child| (child, child))
    });
    assert_eq!((head, count), (0, length));
    if count != arity {
        return;
    }
    for position in 0..arity {
        assert_eq!(args[position], position);
    }
    let actual = uniform_prefix(parameters + prior, &args[..parameters], |id| variables[id]);
    let expected = match parameters {
        0 => true,
        1 => variables[0] == Some(prior),
        _ => variables[0] == Some(prior + 1) && variables[1] == Some(prior),
    };
    assert_eq!(actual == Some(true), expected);
    kani::cover!(parameters == 2 && actual == Some(true));
    kani::cover!(parameters == 1 && prior == 2 && variables[0] == Some(0) && actual == Some(false));
    let result: [usize; 2] = kani::any();
    kani::cover!(
        parameters == 1
            && indices == 1
            && prior == 2
            && actual == Some(true)
            && variables[args[1]].and_then(|index| slot(3, index)) == Some(2)
            && uniform_prefix(4, &result[..1], Some) == Some(true)
            && slot(4, result[1]) == Some(1)
    );
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(7)]
fn no_family_in_indices() {
    let nodes: [Branch; 5] = kani::any();
    for (id, node) in nodes.iter().enumerate() {
        if let Branch::Pair(left, right) = *node {
            kani::assume(left < id && right < id);
        }
    }
    let indices: [usize; 2] = kani::any();
    let count: usize = kani::any();
    kani::assume(count >= 1 && count <= 2 && indices[0] < 5 && indices[1] < 5);
    let mut reachable = [false; 5];
    reachable[indices[0]] = true;
    if count == 2 {
        reachable[indices[1]] = true;
    }
    let mut found = false;
    for id in (0..5).rev() {
        if reachable[id] {
            match nodes[id] {
                Branch::Family => found = true,
                Branch::Pair(left, right) => {
                    reachable[left] = true;
                    reachable[right] = true;
                }
                Branch::Other => (),
            }
        }
    }
    let mut flags = [false; 5];
    occurrences(&mut flags, |id| nodes[id]);
    let actual = recursive_index(&flags, &indices[..count]);
    assert_eq!(actual, found);
    kani::cover!(
        count == 1
            && indices[0] == 4
            && matches!(nodes[4], Branch::Pair(3, 2))
            && matches!(nodes[3], Branch::Pair(1, 0))
            && matches!(nodes[0], Branch::Family)
            && actual
    );
    kani::cover!(count == 2 && !actual && matches!(nodes[0], Branch::Family));
}
