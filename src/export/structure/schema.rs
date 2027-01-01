use self::Mismatch::Invalid;
use self::Node::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node<Name, Id> {
    Sort(Name),
    Const(Name),
    Var(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mismatch {
    Conversion,
    Invalid,
}

pub struct Schema<'a, Name, Id> {
    pub family: Name,
    pub constructor: Name,
    pub target: Name,
    pub parameters: &'a [Id],
    pub fields: &'a [Id],
}

pub fn constant<Name: Eq, Id, Level: Copy>(
    name: Name,
    params: &[Name],
    levels: &[Level],
    param: impl Fn(Level) -> Result<Name, Mismatch>,
) -> Result<Node<Name, Id>, Mismatch> {
    if levels.len() != params.len() {
        return Err(Invalid);
    }
    for (&level, expected) in levels.iter().zip(params) {
        if &param(level)? != expected {
            return Err(Invalid);
        }
    }
    Ok(Const(name))
}

pub fn parameter_sort(parameters: &[usize], index: usize, lift: usize) -> Option<usize> {
    let offset = index.checked_sub(lift)?;
    parameters.iter().rev().nth(offset).copied()
}

pub fn field<Name: Eq, Id: Copy + Eq>(
    read: &impl Fn(Id) -> Option<Node<Name, Id>>,
    mut ty: Id,
    lift: usize,
) -> Option<usize> {
    let mut index = lift;
    loop {
        match read(ty)? {
            Var(end) if end == index => return Some(index - lift),
            Pi(domain, body) if read(domain)? == Var(index) => {
                index = index.checked_add(1)?;
                ty = body;
            }
            _ => return None,
        }
    }
}

fn arguments<Name: Eq, Id: Copy + Eq>(
    read: &impl Fn(Id) -> Result<Node<Name, Id>, Mismatch>,
    mut expr: Id,
    start: usize,
    count: usize,
) -> Result<Id, Mismatch> {
    for offset in 0..count {
        let App(function, argument) = read(expr)? else {
            return Err(Invalid);
        };
        let Var(index) = read(argument)? else {
            return Err(Mismatch::Conversion);
        };
        if index != start + offset {
            return Err(Invalid);
        }
        expr = function;
    }
    Ok(expr)
}

impl<Name: Copy + Eq, Id: Copy + Eq> Schema<'_, Name, Id> {
    pub fn instance(
        &self,
        read: &impl Fn(Id) -> Result<Node<Name, Id>, Mismatch>,
        expr: Id,
        name: Name,
        lift: usize,
    ) -> Result<(), Mismatch> {
        let head = arguments(read, expr, lift, self.parameters.len())?;
        (read(head)? == Const(name)).then_some(()).ok_or(Invalid)
    }

    pub fn elimination(
        &self,
        read: &impl Fn(Id) -> Result<Node<Name, Id>, Mismatch>,
        annotation: impl Fn(Id, Id, usize) -> Result<(), Mismatch>,
        recursor: Id,
        rhs: Id,
    ) -> Result<(), Mismatch> {
        let count = self.fields.len();
        for (rule, mut term) in [(false, recursor), (true, rhs)] {
            let binder = |id| match (rule, read(id)?) {
                (false, Pi(domain, body)) | (true, Lam(domain, body)) => Ok((domain, body)),
                _ => Err(Invalid),
            };
            for &parameter in self.parameters {
                let (actual, body) = binder(term)?;
                annotation(parameter, actual, 0)?;
                term = body;
            }
            let (motive, term) = binder(term)?;
            let Pi(domain, codomain) = read(motive)? else {
                return Err(Invalid);
            };
            self.instance(read, domain, self.family, 0)?;
            if read(codomain)? != Sort(self.target) {
                return Err(Invalid);
            }
            let (mut minor, mut rest) = binder(term)?;
            for &field in self.fields {
                let Pi(actual, body) = read(minor)? else {
                    return Err(Invalid);
                };
                annotation(field, actual, 1)?;
                minor = body;
                if rule {
                    let (actual, body) = binder(rest)?;
                    annotation(field, actual, 2)?;
                    rest = body;
                }
            }
            let App(predicate, value) = read(minor)? else {
                return Err(Invalid);
            };
            if read(predicate)? != Var(count) {
                return Err(Invalid);
            }
            let partial = arguments(read, value, 0, count)?;
            self.instance(read, partial, self.constructor, count + 1)?;
            if rule {
                if read(arguments(read, rest, 0, count)?)? != Var(count) {
                    return Err(Invalid);
                }
            } else {
                let (major, result) = binder(rest)?;
                self.instance(read, major, self.family, 2)?;
                if read(arguments(read, result, 0, 1)?)? != Var(2) {
                    return Err(Invalid);
                }
            }
        }
        Ok(())
    }
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn field_parameters() {
    let parameters: [usize; 4] = kani::any();
    let count: usize = kani::any();
    let index: usize = kani::any();
    let lift: usize = kani::any();
    kani::assume(count <= 4 && lift <= 6);
    let mut expected = None;
    for slot in 0..count {
        if index == lift + count - 1 - slot {
            expected = Some(parameters[slot]);
        }
    }
    assert_eq!(parameter_sort(&parameters[..count], index, lift), expected);
    kani::cover!(count == 3 && lift == 2 && index == 2 && expected.is_some());
    kani::cover!(count == 2 && lift == 1 && index == 0 && expected.is_none());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(7)]
fn lifted_field() {
    let lift: usize = kani::any();
    let arity: usize = kani::any();
    let indices: [usize; 5] = kani::any();
    kani::assume(lift <= 2 && arity <= 4);
    let read = |id: usize| -> Option<Node<(), usize>> {
        Some(if id < arity {
            Pi(id + 5, id + 1)
        } else {
            Var(indices[id % 5])
        })
    };
    let result = field(&read, 0, lift);
    let mut well_scoped = true;
    for position in 0..=arity {
        well_scoped &= indices[position] == lift + position;
    }
    assert_eq!(result, well_scoped.then_some(arity));
    kani::cover!(result == Some(4) && lift == 2);
    kani::cover!(result.is_none() && arity == 2 && lift == 1);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn telescope_arguments() {
    let count: usize = kani::any();
    let start: usize = kani::any();
    let indices: [usize; 4] = kani::any();
    kani::assume(count <= 4 && start <= 5);
    let read = |id: usize| -> Result<Node<(), usize>, Mismatch> {
        Ok(if id < 4 {
            App(id + 1, id + 4)
        } else {
            Var(indices[id - 4])
        })
    };
    let result = arguments(&read, 0, start, count);
    let mut ordered = true;
    for position in 0..count {
        ordered &= indices[position] == start + position;
    }
    assert_eq!(result, ordered.then_some(count).ok_or(Invalid));
    kani::cover!(count == 3 && start == 2 && result.is_ok());
    kani::cover!(count == 2 && start == 0 && indices[0] == 1 && result.is_err());
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn structure_rule() {
    let schema = Schema {
        family: 1u8,
        constructor: 2,
        target: 4,
        parameters: &[0],
        fields: &[4],
    };
    let vars: [usize; 12] = kani::any();
    let names: [u8; 6] = kani::any();
    let nodes: [Node<u8, usize>; 38] = [
        Sort(names[0]),
        Const(names[1]),
        Sort(names[3]),
        Const(names[4]),
        Var(vars[0]),
        Var(vars[1]),
        Var(vars[2]),
        Var(vars[3]),
        Var(vars[4]),
        Var(vars[5]),
        Var(vars[6]),
        Var(vars[7]),
        Var(vars[8]),
        Var(vars[9]),
        Var(vars[10]),
        Var(vars[11]),
        Pi(0, 0),
        App(1, 5),
        Pi(4, 17),
        Pi(0, 18),
        App(1, 6),
        Pi(20, 2),
        App(3, 8),
        App(22, 9),
        App(10, 23),
        Pi(7, 24),
        App(1, 11),
        App(12, 13),
        Pi(26, 27),
        Pi(25, 28),
        Pi(21, 29),
        Pi(0, 30),
        App(15, 9),
        Lam(14, 32),
        Lam(25, 33),
        Lam(21, 34),
        Lam(0, 35),
        App(9, 15),
    ];
    let swapped: bool = kani::any();
    let family = constant(names[1], &[3], &[names[2]], Ok);
    let constructor = constant(names[4], &[3], &[names[5]], Ok);
    let read = |id: usize| match id {
        1 => family,
        3 => constructor,
        32 if swapped => Ok(nodes[37]),
        _ => Ok(nodes[id]),
    };
    let accepted = read(0) == Ok(Sort(3))
        && read(4) == Ok(Var(0))
        && schema.instance(&read, 17, schema.family, 1).is_ok()
        && schema
            .elimination(
                &read,
                |expected, actual, lift| {
                    let matches = if lift == 0 {
                        read(expected)? == read(actual)?
                    } else {
                        read(actual)? == Var(lift)
                    };
                    matches.then_some(()).ok_or(Invalid)
                },
                31,
                36,
            )
            .is_ok();
    let expected = !swapped
        && matches!(names, [3, 1, 3, 4, 2, 3])
        && matches!(vars, [0, 1, 0, 1, 2, 0, 1, 2, 2, 0, 2, 1]);
    assert_eq!(accepted, expected);
    kani::cover!(accepted);
    kani::cover!(swapped && !accepted);
}
