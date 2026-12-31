use super::CheckError::{self, Invalid, Unsupported};

#[derive(Clone, Copy)]
pub enum Shape<'a> {
    Lam(usize, usize),
    App(usize, usize),
    Var(usize),
    Const(usize, &'a [usize]),
    Other,
}

pub trait TermView {
    type Domain;

    fn shape(&self, id: usize) -> Result<Shape<'_>, CheckError>;
    fn domain(&self, expected: &Self::Domain, id: usize, depth: usize) -> Result<bool, CheckError>;
}

pub enum Argument<'a> {
    Plain,
    Direct {
        recursor: usize,
        levels: &'a [usize],
    },
}

pub struct CheckedBranch<'a, Domain> {
    pub constructor: usize,
    pub prefix: &'a [Domain],
    pub minor: usize,
    pub fields: &'a [(Domain, Argument<'a>)],
}

pub struct SuppliedRule {
    pub constructor: usize,
    pub nfields: usize,
    pub rhs: usize,
}

const MISMATCH: CheckError = Invalid("computation rule");

fn variable(view: &impl TermView, id: usize, depth: usize, slot: usize) -> Result<(), CheckError> {
    match view.shape(id)? {
        Shape::Var(index) if index < depth && depth - 1 - index == slot => Ok(()),
        _ => Err(MISMATCH),
    }
}

fn application(view: &impl TermView, id: usize) -> Result<(usize, usize), CheckError> {
    match view.shape(id)? {
        Shape::App(function, argument) => Ok((function, argument)),
        _ => Err(MISMATCH),
    }
}

pub fn check_rule<Domain>(
    view: &impl TermView<Domain = Domain>,
    branch: &CheckedBranch<'_, Domain>,
    supplied: SuppliedRule,
) -> Result<(), CheckError> {
    let start = branch.prefix.len();
    if branch.minor >= start {
        return Err(Unsupported("missing minor slot"));
    }
    if supplied.constructor != branch.constructor || supplied.nfields != branch.fields.len() {
        return Err(MISMATCH);
    }
    let mut body = supplied.rhs;
    let domains = branch
        .prefix
        .iter()
        .chain(branch.fields.iter().map(|(ty, _)| ty));
    for (depth, expected) in domains.enumerate() {
        let Shape::Lam(annotation, rest) = view.shape(body)? else {
            return Err(MISMATCH);
        };
        if !view.domain(expected, annotation, depth)? {
            return Err(MISMATCH);
        }
        body = rest;
    }
    let depth = start + branch.fields.len();
    for (offset, (_, kind)) in branch.fields.iter().enumerate().rev() {
        let Argument::Direct { recursor, levels } = kind else {
            continue;
        };
        let (rest, call) = application(view, body)?;
        let (mut head, field) = application(view, call)?;
        variable(view, field, depth, start + offset)?;
        for slot in (0..start).rev() {
            let (function, argument) = application(view, head)?;
            variable(view, argument, depth, slot)?;
            head = function;
        }
        match view.shape(head)? {
            Shape::Const(name, args) if name == *recursor && args == *levels => (),
            _ => return Err(MISMATCH),
        }
        body = rest;
    }
    for slot in (start..depth).rev() {
        let (function, field) = application(view, body)?;
        variable(view, field, depth, slot)?;
        body = function;
    }
    variable(view, body, depth, branch.minor)
}

#[cfg(kani)]
mod proof {
    use super::{Argument::*, Shape::*, *};

    struct Spine<'a>(&'a [Shape<'a>]);

    impl TermView for Spine<'_> {
        type Domain = usize;

        fn shape(&self, id: usize) -> Result<Shape<'_>, CheckError> {
            Ok(self.0[id])
        }

        fn domain(&self, expected: &usize, id: usize, depth: usize) -> Result<bool, CheckError> {
            Ok(*expected == id && depth == id)
        }
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn equation_binder_slots() {
        let annotations: [usize; 4] = kani::any();
        let minor = if kani::any() { 1 } else { 2 };
        let head = kani::any();
        let variable = kani::any();
        let field = kani::any();
        let rhs = kani::any();
        kani::assume(rhs <= 2);
        let nodes = [
            Lam(0, 1),
            Lam(annotations[0], 2),
            Lam(annotations[1], 3),
            Lam(annotations[2], 4),
            Lam(annotations[3], 5),
            App(6, 7),
            if variable { Var(head) } else { Other },
            Var(field),
        ];
        let branch = CheckedBranch {
            constructor: 8,
            prefix: &[0, 1, 2],
            minor,
            fields: &[(3, Plain)],
        };
        let supplied = SuppliedRule {
            constructor: kani::any(),
            nfields: kani::any(),
            rhs,
        };
        let expected = supplied.constructor == 8
            && supplied.nfields == 1
            && rhs == 1
            && matches!(annotations, [0, 1, 2, 3])
            && variable
            && field == 0
            && ((minor == 1 && head == 2) || (minor == 2 && head == 1));
        let accepted = check_rule(&Spine(&nodes), &branch, supplied).is_ok();
        kani::cover!(accepted && minor == 1);
        kani::cover!(accepted && minor == 2);
        kani::cover!(!accepted && matches!(annotations, [0, 1, 2, 2]) && rhs == 1);
        assert_eq!(accepted, expected);
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn equation_recursive_arguments() {
        let fields: [usize; 2] = kani::any();
        let left: [usize; 3] = kani::any();
        let right: [usize; 3] = kani::any();
        let targets: [usize; 2] = kani::any();
        let levels: [usize; 2] = kani::any();
        let body = kani::any();
        kani::assume((23..=25).contains(&body));
        let nodes = [
            Lam(0, 1),
            Lam(1, 2),
            Lam(2, 3),
            Lam(3, body),
            Var(2),
            Var(fields[0]),
            Var(fields[1]),
            App(4, 5),
            App(7, 6),
            Const(targets[0], &levels[..1]),
            Var(left[0]),
            Var(left[1]),
            Var(left[2]),
            App(9, 10),
            App(13, 11),
            App(14, 12),
            Const(targets[1], &levels[1..]),
            Var(right[0]),
            Var(right[1]),
            Var(right[2]),
            App(16, 17),
            App(20, 18),
            App(21, 19),
            App(8, 15),
            App(23, 22),
            App(24, 22),
        ];
        let branch = CheckedBranch {
            constructor: 8,
            prefix: &[0, 1],
            minor: 1,
            fields: &[
                (
                    2,
                    Direct {
                        recursor: 11,
                        levels: &[1],
                    },
                ),
                (
                    3,
                    Direct {
                        recursor: 7,
                        levels: &[0],
                    },
                ),
            ],
        };
        let supplied = SuppliedRule {
            constructor: 8,
            nfields: 2,
            rhs: 0,
        };
        let heads =
            matches!(fields, [1, 0]) && matches!(targets, [11, 7]) && matches!(levels, [1, 0]);
        let args = matches!(left, [3, 2, 1]) && matches!(right, [3, 2, 0]);
        let expected = body == 24 && heads && args;
        let accepted = check_rule(&Spine(&nodes), &branch, supplied).is_ok();
        kani::cover!(accepted);
        kani::cover!(!accepted && body == 23 && heads && args);
        kani::cover!(!accepted && body == 25 && heads && args);
        kani::cover!(
            !accepted
                && body == 24
                && heads
                && matches!(left, [3, 2, 0])
                && matches!(right, [3, 2, 1])
        );
        assert_eq!(accepted, expected);
    }
}
