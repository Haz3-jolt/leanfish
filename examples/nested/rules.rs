#[cfg(not(kani))]
use super::field;
#[cfg(kani)]
#[path = "../../src/export/recursive/field.rs"]
pub mod field;

use self::field::{Field, Head, classify};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Use {
    Direct,
    Domain(usize),
    Nonuniform,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Nonuniform,
    Negative,
    Proposition,
    Universe,
    Unknown,
}

pub fn eligibility(parameters: usize, fields: &[Use]) -> Result<u8, Failure> {
    if !(1..=2).contains(&parameters) || fields.len() > 8 {
        return Err(Failure::Unknown);
    }
    let mut mask = (1 << parameters) - 1;
    for field in fields {
        match *field {
            Use::Direct => (),
            Use::Domain(slot) if slot < parameters => mask &= !(1 << slot),
            Use::Nonuniform => return Err(Failure::Nonuniform),
            _ => return Err(Failure::Unknown),
        }
    }
    Ok(mask)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub enum Sort {
    Prop,
    Type(usize),
}

#[derive(Clone, Copy)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Instance {
    pub checked: bool,
    pub mask: u8,
    pub domain: Sort,
    pub result: Sort,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Selection {
    pub position: usize,
    pub arguments: [Option<Field>; 2],
}

pub fn occurrence(
    container: Instance,
    family: Sort,
    parameters: usize,
    prior: usize,
    args: &[usize],
    node: impl Fn(usize) -> Head,
) -> Result<Selection, Failure> {
    if args.is_empty() || args.len() > 2 || parameters > 2 || prior >= 8 {
        return Err(Failure::Unknown);
    }
    let mut position = None;
    let mut arguments = [None; 2];
    for (slot, &arg) in args.iter().enumerate() {
        arguments[slot] = classify(arg, parameters, prior, &node);
        match arguments[slot] {
            Some(Field::Parameter(_)) => (),
            Some(Field::Recursive) if position.is_none() => position = Some(slot),
            _ => return Err(Failure::Unknown),
        }
    }
    let slot = position.ok_or(Failure::Unknown)?;
    if container.mask & (1 << slot) == 0 {
        return Err(Failure::Negative);
    }
    if container.result == Sort::Prop && family != Sort::Prop {
        return Err(Failure::Proposition);
    }
    if container.domain != family || container.result != family {
        return Err(Failure::Universe);
    }
    if !container.checked || family == Sort::Prop {
        return Err(Failure::Unknown);
    }
    Ok(Selection {
        position: slot,
        arguments,
    })
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(10)]
fn eligible_positions() {
    let fields: [Use; 8] = kani::any();
    let size: usize = kani::any();
    let parameters: usize = kani::any();
    kani::assume(size <= 8 && (1..=2).contains(&parameters));
    let result = eligibility(parameters, &fields[..size]);
    let mut valid = true;
    let mut positive = [true, parameters == 2];
    for index in 0..8 {
        if index < size {
            match fields[index] {
                Use::Direct => (),
                Use::Domain(0) => positive[0] = false,
                Use::Domain(1) if parameters == 2 => positive[1] = false,
                _ => valid = false,
            }
        }
    }
    assert_eq!(result.is_ok(), valid);
    if let Ok(mask) = result {
        assert_eq!(mask, positive[0] as u8 + 2 * positive[1] as u8);
    }
    kani::cover!(size == 8 && result == Ok(3));
    kani::cover!(parameters == 2 && result == Ok(2));
    kani::cover!(result == Err(Failure::Nonuniform));
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(7)]
fn nested_spines() {
    let nodes: [Head; 6] = kani::any();
    let node = |id: usize| nodes.get(id).copied().unwrap_or(Head::Other);
    let container: Instance = kani::any();
    let family: Sort = kani::any();
    let parameters: usize = kani::any();
    let prior: usize = kani::any();
    let count: usize = kani::any();
    kani::assume(parameters <= 2 && prior < 8 && (1..=2).contains(&count));
    let result = occurrence(container, family, parameters, prior, &[0, 1][..count], node);
    if let Ok(selection) = &result {
        let slot = selection.position;
        assert!(slot < count && container.checked && container.mask & (1 << slot) != 0);
        assert_eq!(selection.arguments[slot], Some(Field::Recursive));
        assert!(family != Sort::Prop && family == container.result && family == container.domain);
        let uniform = match (parameters, nodes[slot]) {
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
        assert!(uniform);
        if count == 2 {
            assert!(matches!(nodes[1 - slot], Head::Variable(index)
                if prior <= index && index < prior + parameters
                && selection.arguments[1 - slot] == Some(Field::Parameter(prior + parameters - 1 - index))));
        } else {
            assert_eq!(selection.arguments[1], None);
        }
    }
    kani::cover!(
        parameters == 2
            && prior == 1
            && matches!(&result, Ok(selection) if selection.position == 1)
    );
    kani::cover!(result == Err(Failure::Negative));
    kani::cover!(result == Err(Failure::Universe));
    kani::cover!(result == Err(Failure::Proposition));
}
