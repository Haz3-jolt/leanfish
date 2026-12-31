use self::Node::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node<Name, Id> {
    Type(Option<Name>),
    Sort(Name),
    Const(Name, Option<Name>),
    Var(usize),
    Pi(Id, Id),
    Lam(Id, Id),
    App(Id, Id),
}

pub struct Schema<Name> {
    pub family: Name,
    pub constructor: Name,
    pub universe: Option<Name>,
    pub target: Name,
}

fn field<Name: Eq, Id: Copy + Eq>(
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

fn application<Name: Eq, Id: Eq>(
    read: &impl Fn(Id) -> Option<Node<Name, Id>>,
    expr: Id,
    head: Node<Name, Id>,
    arg: usize,
) -> Option<()> {
    let App(function, argument) = read(expr)? else {
        return None;
    };
    (read(function)? == head && read(argument)? == Var(arg)).then_some(())
}

impl<Name: Copy + Eq> Schema<Name> {
    pub fn formation<Id: Copy + Eq>(
        &self,
        read: &impl Fn(Id) -> Option<Node<Name, Id>>,
        family: Id,
        constructor: Id,
    ) -> Option<usize> {
        let Pi(param, result) = read(family)? else {
            return None;
        };
        let Pi(annotation, body) = read(constructor)? else {
            return None;
        };
        let Pi(payload, output) = read(body)? else {
            return None;
        };
        for sort in [param, result, annotation] {
            if read(sort)? != Type(self.universe) {
                return None;
            }
        }
        application(read, output, Const(self.family, self.universe), 1)?;
        field(read, payload, 0)
    }

    pub fn elimination<Id: Copy + Eq>(
        &self,
        read: &impl Fn(Id) -> Option<Node<Name, Id>>,
        arity: usize,
        recursor: Id,
        rhs: Id,
    ) -> Option<()> {
        let family = Const(self.family, self.universe);
        let Pi(param, body) = read(recursor)? else {
            return None;
        };
        let Pi(motive, body) = read(body)? else {
            return None;
        };
        let Pi(minor, body) = read(body)? else {
            return None;
        };
        let Pi(major, result) = read(body)? else {
            return None;
        };
        application(read, major, family, 2)?;
        application(read, result, Var(2), 0)?;

        let Lam(rule_param, rule) = read(rhs)? else {
            return None;
        };
        let Lam(rule_motive, rule) = read(rule)? else {
            return None;
        };
        let Lam(rule_minor, rule) = read(rule)? else {
            return None;
        };
        let Lam(payload, computation) = read(rule)? else {
            return None;
        };
        if field(read, payload, 2)? != arity {
            return None;
        }
        application(read, computation, Var(1), 0)?;

        for (parameter, motive, minor) in [
            (param, motive, minor),
            (rule_param, rule_motive, rule_minor),
        ] {
            let Pi(domain, codomain) = read(motive)? else {
                return None;
            };
            if read(parameter)? != Type(self.universe) || read(codomain)? != Sort(self.target) {
                return None;
            }
            application(read, domain, family, 0)?;
            let Pi(payload, conclusion) = read(minor)? else {
                return None;
            };
            if field(read, payload, 1)? != arity {
                return None;
            }
            let App(predicate, value) = read(conclusion)? else {
                return None;
            };
            let App(partial, item) = read(value)? else {
                return None;
            };
            if read(predicate)? != Var(1) || read(item)? != Var(0) {
                return None;
            }
            application(read, partial, Const(self.constructor, self.universe), 2)?;
        }
        Some(())
    }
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
#[kani::unwind(5)]
fn structure_rule() {
    let schema = Schema {
        family: 1u8,
        constructor: 2,
        universe: Some(3),
        target: 4,
    };
    let vars: [usize; 12] = kani::any();
    let names: [u8; 6] = kani::any();
    let nodes: [Node<u8, usize>; 38] = [
        Type(Some(names[0])),
        Const(names[1], Some(names[2])),
        Sort(names[3]),
        Const(names[4], Some(names[5])),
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
    let read = |id: usize| Some(nodes[if swapped && id == 32 { 37 } else { id }]);
    let accepted = schema
        .formation(&read, 16, 19)
        .and_then(|arity| schema.elimination(&read, arity, 31, 36))
        .is_some();
    let expected = !swapped
        && matches!(names, [3, 1, 3, 4, 2, 3])
        && matches!(vars, [0, 1, 0, 1, 2, 0, 1, 2, 2, 0, 2, 1]);
    assert_eq!(accepted, expected);
    kani::cover!(accepted);
    kani::cover!(swapped && !accepted);
}
