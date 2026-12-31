#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Sort(u32),
    Var(u32),
    Const(u32, u32),
    Rec(u32, u32, u32),
    Pi(u32, u32),
    Lam(u32, u32),
    App(u32, u32),
}

use Term::*;

#[cfg(kani)]
#[path = "proof.rs"]
mod proof;

pub struct Signature {
    pub name: u32,
    pub params: Vec<u32>,
    pub ty: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(kani, derive(kani::Arbitrary))]
pub struct Flags {
    pub large: bool,
    pub is_k: bool,
    pub rec_k: bool,
    pub impredicative: bool,
    pub eta: bool,
    pub projections: bool,
    pub recursive: bool,
    pub unsafe_decl: bool,
}

pub struct Candidate {
    pub family: Signature,
    pub ctor: Signature,
    pub rec: Signature,
    pub target_names: [Option<u32>; 2],
    pub params: u32,
    pub indices: u32,
    pub fields: u32,
    pub rhs: Option<u32>,
    pub flags: Flags,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported,
    Invalid,
}

use Error::{Invalid, Unsupported};
type Check<T> = Result<T, Error>;

fn require(condition: bool) -> Check<()> {
    condition.then_some(()).ok_or(Invalid)
}

#[derive(Clone, Copy)]
pub struct Terms<'a>(pub &'a dyn Fn(u32) -> Check<Term>);

impl Terms<'_> {
    fn get(self, id: u32) -> Check<Term> {
        self.0(id)
    }

    #[cfg(kani)]
    pub fn recursor(self, value: u32) -> Option<u32> {
        let (_, call) = self.telescope::<4>(value, true).ok()?;
        let (Rec(name, _, _), _) = self.spine::<6>(call).ok()? else {
            return None;
        };
        Some(name)
    }

    fn telescope<const N: usize>(self, mut id: u32, lambda: bool) -> Check<([u32; N], u32)> {
        let mut domains = [0; N];
        for slot in &mut domains {
            let (domain, body) = match self.get(id)? {
                Pi(domain, body) if !lambda => (domain, body),
                Lam(domain, body) if lambda => (domain, body),
                _ => return Err(Invalid),
            };
            *slot = domain;
            id = body;
        }
        Ok((domains, id))
    }

    fn spine<const N: usize>(self, mut id: u32) -> Check<(Term, [u32; N])> {
        let mut args = [0; N];
        for slot in args.iter_mut().rev() {
            let App(function, argument) = self.get(id)? else {
                return Err(Invalid);
            };
            *slot = argument;
            id = function;
        }
        Ok((self.get(id)?, args))
    }

    fn application<const N: usize>(self, id: u32, head: Term, args: [Term; N]) -> Check<()> {
        let (function, actual) = self.spine::<N>(id)?;
        require(function == head)?;
        for (&argument, expected) in actual.iter().zip(args) {
            require(self.get(argument)? == expected)?;
        }
        Ok(())
    }

    fn constructor_domain(self, id: u32, expected: Term) -> Check<()> {
        match self.get(id)? {
            App(..) | Const(..) | Rec(..) => Err(Unsupported),
            actual => require(actual == expected),
        }
    }
}

struct Schema {
    level: u32,
    family: Term,
    ctor: Term,
}

impl Schema {
    fn at_refl(&self, terms: Terms<'_>, id: u32, shift: u32) -> Check<()> {
        let (function, [at, witness]) = terms.spine(id)?;
        require(function == Var(shift))?;
        let Var(point) = terms.get(at)? else {
            return Err(Unsupported);
        };
        require(point == shift + 1)?;
        terms.application(witness, self.ctor, [Var(shift + 2), Var(shift + 1)])
    }

    fn premises(&self, terms: Terms<'_>, root: u32, target: u32, lambda: bool) -> Check<u32> {
        let ([carrier, point, motive, minor], body) = terms.telescope(root, lambda)?;
        require(terms.get(carrier)? == Sort(self.level) && terms.get(point)? == Var(0))?;
        let ([index, proof], sort) = terms.telescope(motive, false)?;
        require(terms.get(index)? == Var(1) && terms.get(sort)? == Sort(target))?;
        terms.application(proof, self.family, [Var(2), Var(1), Var(0)])?;
        self.at_refl(terms, minor, 0)?;
        Ok(body)
    }
}

impl Candidate {
    pub fn validate(&self, terms: Terms<'_>) -> Check<Eliminator> {
        let schema = self.derive(terms)?;
        schema.check_rec(terms, &self.rec, self.rhs, self.target_names)?;
        Ok(Eliminator {
            family: self.family.name,
            rec: self.rec.name,
            ctor: self.ctor.name,
        })
    }

    fn derive(&self, terms: Terms<'_>) -> Check<Schema> {
        let &[level] = self.family.params.as_slice() else {
            return Err(Unsupported);
        };
        let ([carrier, point, index], sort) = terms
            .telescope(self.family.ty, false)
            .map_err(|_| Unsupported)?;
        if terms.get(sort)? != Sort(0)
            || terms.get(carrier)? != Sort(level)
            || terms.get(point)? != Var(0)
            || terms.get(index)? != Var(1)
        {
            return Err(Unsupported);
        }
        require(level != 0 && self.ctor.params == [level])?;
        require(self.params.checked_add(self.indices) == Some(3))?;
        if self.params != 2 {
            return Err(Unsupported);
        }
        let schema = Schema {
            level,
            family: Const(self.family.name, level),
            ctor: Const(self.ctor.name, level),
        };
        let ([carrier, point], result) = terms.telescope(self.ctor.ty, false)?;
        terms.constructor_domain(carrier, Sort(level))?;
        terms.constructor_domain(point, Var(0))?;
        if let Pi(domain, _) = terms.get(result)? {
            if terms.get(domain)? == Var(1) {
                require(
                    self.fields != 0
                        && self.flags.impredicative
                        && !self.flags.large
                        && !self.flags.is_k
                        && !self.flags.rec_k
                        && self.rec.params == [level],
                )?;
            }
            return Err(Unsupported);
        }
        let (head, [carrier, point, index]) = terms.spine(result)?;
        require(
            head == schema.family && terms.get(carrier)? == Var(1) && terms.get(point)? == Var(0),
        )?;
        match terms.get(index)? {
            Var(0) => {}
            Var(_) => return Err(Invalid),
            _ => return Err(Unsupported),
        }
        if !self.flags.large && self.rhs.is_none() {
            return Err(Unsupported);
        }
        require(
            self.fields == 0
                && self.flags
                    == Flags {
                        large: true,
                        is_k: true,
                        rec_k: true,
                        impredicative: false,
                        eta: false,
                        projections: false,
                        recursive: false,
                        unsafe_decl: false,
                    },
        )?;
        Ok(schema)
    }
}

impl Schema {
    fn check_rec(
        &self,
        terms: Terms<'_>,
        rec: &Signature,
        rhs: Option<u32>,
        [base, suffixed]: [Option<u32>; 2],
    ) -> Check<()> {
        let &[target, source] = rec.params.as_slice() else {
            return Err(Invalid);
        };
        require(source == self.level && target != 0 && target != source)?;
        let expected = if base == Some(self.level) {
            suffixed
        } else {
            base
        };
        require(expected == Some(target))?;
        let tail = self.premises(terms, rec.ty, target, false)?;
        let ([at, major], conclusion) = terms.telescope(tail, false)?;
        require(terms.get(at)? == Var(3))?;
        terms.application(major, self.family, [Var(4), Var(3), Var(0)])?;
        terms.application(conclusion, Var(3), [Var(1), Var(0)])?;
        let body = self.premises(terms, rhs.ok_or(Invalid)?, target, true)?;
        require(terms.get(body)? == Var(0))
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct Eliminator {
    family: u32,
    rec: u32,
    ctor: u32,
}

#[cfg(kani)]
impl Eliminator {
    pub fn compute(&self, terms: Terms<'_>, probe: &Signature, value: u32) -> Check<u32> {
        let &[level, target] = probe.params.as_slice() else {
            return Err(Unsupported);
        };
        require(level != 0 && target != 0 && level != target)?;
        let schema = Schema {
            level,
            family: Const(self.family, level),
            ctor: Const(self.ctor, level),
        };
        let result = schema
            .premises(terms, probe.ty, target, false)
            .map_err(|_| Unsupported)?;
        schema.at_refl(terms, result, 1).map_err(|_| Unsupported)?;
        // Match the same bounded telescope on both sides. A syntactic
        // mismatch may need conversion, but a sort cannot be the bound A.
        let call = match schema.premises(terms, value, target, true) {
            Ok(call) => call,
            Err(_) => {
                let ([carrier, point, _, _], _) = terms.telescope(value, true)?;
                if let Sort(actual) = terms.get(carrier)? {
                    require(actual == level)?;
                }
                match terms.get(point)? {
                    Var(index) => require(index == 0)?,
                    Sort(_) | Pi(..) | Lam(..) => return Err(Invalid),
                    _ => {}
                }
                return Err(Unsupported);
            }
        };
        let (head, [carrier, point, motive, seed, index, major]) = terms.spine(call)?;
        // A different carrier can legitimately instantiate other universes.
        if !matches!(terms.get(carrier)?, Var(_)) {
            return Err(Unsupported);
        }
        if matches!(terms.get(major)?, Var(_)) {
            return Err(Invalid);
        }
        let (witness, [ctor_type, ctor_point]) = terms.spine(major).map_err(|_| Unsupported)?;
        if witness != schema.ctor {
            return Err(Unsupported);
        }
        for (argument, expected) in [
            (carrier, 3),
            (point, 2),
            (motive, 1),
            (seed, 0),
            (index, 2),
            (ctor_type, 3),
            (ctor_point, 2),
        ] {
            let Var(actual) = terms.get(argument)? else {
                return Err(Unsupported);
            };
            require(actual == expected)?;
        }
        require(head == Rec(self.rec, target, level))?;
        Ok(seed)
    }
}
