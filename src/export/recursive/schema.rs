use super::field::{Field, fold_recursive};
use super::{Name, Universe};
use Term::{Const, Sort, Var};

#[derive(Clone)]
pub enum Term {
    Sort(Universe),
    Var(usize),
    Const(Name, Vec<Universe>),
    App(Box<Term>, Box<Term>),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
}

impl Term {
    pub fn app(self, arg: Self) -> Self {
        Self::App(Box::new(self), Box::new(arg))
    }

    pub fn apply(self, slots: std::ops::Range<usize>) -> Self {
        slots.fold(self, |term, slot| term.app(Var(slot)))
    }

    pub fn pi(self, domains: &[Self]) -> Self {
        domains.iter().rev().fold(self, |body, domain| {
            Self::Pi(Box::new(domain.clone()), Box::new(body))
        })
    }

    pub fn lam(self, domains: &[Self]) -> Self {
        domains.iter().rev().fold(self, |body, domain| {
            Self::Lam(Box::new(domain.clone()), Box::new(body))
        })
    }
}

pub struct Constructor {
    pub name: Name,
    pub fields: Vec<Field>,
}

pub struct Family {
    pub name: Name,
    pub rec: Name,
    pub universes: Vec<Name>,
    pub levels: Vec<Universe>,
    pub parameters: Vec<Term>,
    pub constructors: Vec<Constructor>,
}

impl Family {
    pub fn applied(&self, name: Name) -> Term {
        Const(name, self.levels.clone()).apply(0..self.parameters.len())
    }

    pub fn fields(&self, ctor: &Constructor) -> Vec<Term> {
        ctor.fields
            .iter()
            .map(|field| match *field {
                Field::Recursive => self.applied(self.name),
                Field::Parameter(slot) => Var(slot),
            })
            .collect()
    }

    pub fn eliminator(&self, level: Universe) -> (Term, Vec<Term>) {
        let mut prefix = self.parameters.clone();
        let motive = prefix.len();
        prefix.push(Sort(level).pi(&[self.applied(self.name)]));
        for ctor in &self.constructors {
            let start = prefix.len();
            let minor =
                fold_recursive(&ctor.fields, start, self.fields(ctor), |mut minor, slot| {
                    minor.push(Var(motive).app(Var(slot)));
                    minor
                });
            let constructed = self
                .applied(ctor.name)
                .apply(start..start + ctor.fields.len());
            prefix.push(Var(motive).app(constructed).pi(&minor));
        }
        let major = prefix.len();
        let ty = Var(motive)
            .app(Var(major))
            .pi(&[self.applied(self.name)])
            .pi(&prefix);
        let mut levels = vec![level];
        levels.extend(&self.levels);
        let call = Const(self.rec, levels).apply(0..major);
        let mut rules = Vec::new();
        for (index, ctor) in self.constructors.iter().enumerate() {
            let minor = Var(motive + 1 + index).apply(major..major + ctor.fields.len());
            let rhs = fold_recursive(&ctor.fields, major, minor, |rhs, slot| {
                rhs.app(call.clone().app(Var(slot)))
            });
            rules.push(rhs.lam(&self.fields(ctor)).lam(&prefix));
        }
        (ty, rules)
    }
}
