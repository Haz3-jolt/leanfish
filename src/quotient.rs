#[cfg(kani)]
#[path = "quotient/proofs.rs"]
mod proofs;
#[cfg(not(kani))]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum Symbol {
    Equality,
    Refl,
    Quot,
    Mk,
    Lift,
    Ind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum Source {
    CheckedEq,
    CheckedRefl,
    Primitive(Symbol),
    Ordinary,
    Unchecked,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Level {
    Zero,
    Param(u32),
    MaxOne(u32),
}

#[derive(Debug, PartialEq, Eq)]
enum Term {
    Sort(Level),
    Var(u32),
    Const(Symbol, Level),
    Pi(Box<Term>, Box<Term>),
    App(Box<Term>, Box<Term>),
}

fn pi(domain: Term, body: Term) -> Term {
    Term::Pi(Box::new(domain), Box::new(body))
}

fn apply(head: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(head, |function, argument| {
        Term::App(Box::new(function), Box::new(argument))
    })
}

fn signature(name: Symbol, params: &[u32]) -> Term {
    use Level::*;
    use Symbol::*;
    use Term::{Const, Sort, Var};

    let first = Param(params[0]);
    let relation = || pi(Var(0), pi(Var(1), Sort(Zero)));
    let quotient = |alpha, rel| apply(Const(Quot, first), [Var(alpha), Var(rel)]);
    let body = match name {
        Equality => return pi(Sort(first), relation()),
        Refl => {
            let result = apply(Const(Equality, first), [Var(1), Var(0), Var(0)]);
            return pi(Sort(first), pi(Var(0), result));
        }
        Quot => Sort(MaxOne(params[0])),
        Mk => pi(Var(1), quotient(2, 1)),
        Lift => {
            let second = Param(params[1]);
            let function = pi(Var(2), Var(1));
            let related = apply(Var(4), [Var(1), Var(0)]);
            let image = |index| apply(Var(3), [Var(index)]);
            let equal = apply(Const(Equality, second), [Var(4), image(2), image(1)]);
            let respects = pi(Var(3), pi(Var(4), pi(related, equal)));
            let result = pi(quotient(4, 3), Var(3));
            pi(Sort(second), pi(function, pi(respects, result)))
        }
        Ind => {
            let motive = pi(quotient(1, 0), Sort(Zero));
            let constructor = apply(Const(Mk, first), [Var(3), Var(2), Var(0)]);
            let minor = pi(Var(2), apply(Var(1), [constructor]));
            let result = pi(quotient(3, 2), apply(Var(2), [Var(0)]));
            pi(motive, pi(minor, result))
        }
    };
    pi(Sort(first), pi(relation(), body))
}

struct Declaration {
    source: Source,
    params: Vec<u32>,
    ty: Term,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
enum Failure {
    Unsupported,
    Forged,
    WrongSignature,
}

fn check_header(name: Symbol, source: Source, params: &[u32]) -> Result<(), Failure> {
    use Symbol::*;

    let expected = match name {
        Equality => Source::CheckedEq,
        Refl => Source::CheckedRefl,
        _ => Source::Primitive(name),
    };
    if source == Source::Unchecked {
        return Err(Failure::Unsupported);
    }
    if source != expected {
        return Err(Failure::Forged);
    }
    match (name, params) {
        (Lift, [first, second]) if *first != 0 && *second != 0 && first != second => Ok(()),
        (Lift, _) => Err(Failure::WrongSignature),
        (_, [param]) if *param != 0 => Ok(()),
        _ => Err(Failure::WrongSignature),
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Rule(Symbol);

fn check<'env>(
    primitive: Symbol,
    lookup: impl Fn(Symbol) -> Option<&'env Declaration>,
) -> Result<Rule, Failure> {
    prerequisites(primitive, |name| {
        let decl = lookup(name).ok_or(Failure::Unsupported)?;
        check_header(name, decl.source, &decl.params)?;
        if decl.ty != signature(name, &decl.params) {
            return Err(Failure::WrongSignature);
        }
        Ok(())
    })
}

fn prerequisites(
    primitive: Symbol,
    validate: impl Fn(Symbol) -> Result<(), Failure>,
) -> Result<Rule, Failure> {
    use Symbol::*;

    let required: &[Symbol] = match primitive {
        Quot => &[Equality, Refl, Quot],
        Mk => &[Equality, Refl, Quot, Mk],
        Lift => &[Equality, Refl, Quot, Mk, Lift],
        Ind => &[Equality, Refl, Quot, Mk, Ind],
        _ => return Err(Failure::Unsupported),
    };
    for &name in required {
        validate(name)?;
    }
    Ok(Rule(primitive))
}

struct Spine<'a, Id> {
    head: Symbol,
    levels: &'a [u32],
    args: &'a [Id],
}

impl Rule {
    fn reduce<'a, Id: Copy + Eq + 'a>(
        &self,
        call: Spine<'a, Id>,
        whnf: impl FnOnce(Id) -> Option<Spine<'a, Id>>,
    ) -> Option<(Id, Id, &'a [Id])> {
        if call.head != self.0 {
            return None;
        }
        let (level, major_index) = match (call.head, call.levels) {
            (Symbol::Lift, [level, _]) => (level, 5),
            (Symbol::Ind, [level]) => (level, 4),
            _ => return None,
        };
        let major = whnf(*call.args.get(major_index)?)?;
        let [alpha, relation, value] = major.args else {
            return None;
        };
        if major.head != Symbol::Mk
            || major.levels != [*level]
            || *alpha != call.args[0]
            || *relation != call.args[1]
        {
            return None;
        }
        Some((call.args[3], *value, &call.args[major_index + 1..]))
    }
}
