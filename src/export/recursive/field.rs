#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Head<Id = usize> {
    Family,
    Variable(usize),
    Application(Id, Id),
    Other,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Field {
    Parameter(usize),
    Recursive,
}

pub fn fold_recursive<T>(
    fields: &[Field],
    start: usize,
    mut result: T,
    mut step: impl FnMut(T, usize) -> T,
) -> T {
    for (offset, field) in fields.iter().enumerate() {
        if *field == Field::Recursive {
            result = step(result, start + offset);
        }
    }
    result
}

pub fn de_bruijn(slot: usize, depth: usize) -> Option<usize> {
    (slot < depth).then(|| depth - 1 - slot)
}

pub fn classify<Id: Copy + PartialEq>(
    mut root: Id,
    parameters: usize,
    prior_fields: usize,
    node: impl Fn(Id) -> Head<Id>,
) -> Option<Field> {
    let depth = prior_fields.checked_add(parameters)?;
    if let Head::Variable(index) = node(root) {
        return (prior_fields <= index && index < depth)
            .then(|| Field::Parameter(depth - 1 - index));
    }
    for index in prior_fields..depth {
        let Head::Application(function, argument) = node(root) else {
            return None;
        };
        if node(argument) != Head::Variable(index) {
            return None;
        }
        root = function;
    }
    (node(root) == Head::Family).then_some(Field::Recursive)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(7)]
fn only_uniform_direct_fields() {
    let nodes: [Head; 5] = kani::any();
    let parameters: usize = kani::any();
    let prior: usize = kani::any();
    kani::assume(parameters <= 2 && prior <= 8);
    let node = |index| nodes.get(index).copied().unwrap_or(Head::Other);
    let is_family = match (parameters, nodes[0]) {
        (0, Head::Family) => true,
        (1, Head::Application(head, arg)) => {
            node(head) == Head::Family && node(arg) == Head::Variable(prior)
        }
        (2, Head::Application(left, second)) => {
            matches!(node(left), Head::Application(head, first)
                if node(head) == Head::Family && node(first) == Head::Variable(prior + 1))
                && node(second) == Head::Variable(prior)
        }
        _ => false,
    };
    let expected = if is_family {
        Some(Field::Recursive)
    } else if parameters == 2 && nodes[0] == Head::Variable(prior + 1) {
        Some(Field::Parameter(0))
    } else if parameters > 0 && nodes[0] == Head::Variable(prior) {
        Some(Field::Parameter(parameters - 1))
    } else {
        None
    };
    let actual = classify(0, parameters, prior, node);
    kani::cover!(parameters == 2 && actual == Some(Field::Recursive));
    kani::cover!(actual == Some(Field::Parameter(1)));
    assert_eq!(actual, expected);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn recursive_calls_in_field_order() {
    let fields: [Field; 8] = kani::any();
    let size: usize = kani::any();
    let start: usize = kani::any();
    kani::assume(size <= fields.len() && start <= 11);
    let mut selected = [false; 8];
    fold_recursive(&fields[..size], start, size, |previous, slot| {
        let index = de_bruijn(slot, start + size).unwrap();
        assert!(index < previous);
        selected[size - 1 - index] = true;
        index
    });
    kani::cover!(size == 3 && selected[0] && !selected[1] && selected[2]);
    for offset in 0..fields.len() {
        assert_eq!(
            selected[offset],
            offset < size && fields[offset] == Field::Recursive
        );
    }
}
