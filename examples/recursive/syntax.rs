#[derive(Debug)]
pub enum Node {
    Sort(usize),
    Var(usize),
    Const(usize, Vec<usize>),
    Pi(usize, usize),
    Lam(usize, usize),
    App(usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    Sort(usize),
    Var(usize),
    Const(usize, Vec<usize>),
    App(Box<Term>, Box<Term>),
    Pi(Box<Term>, Box<Term>),
    Lam(Box<Term>, Box<Term>),
}

impl Term {
    pub fn app(self, arg: Self) -> Self {
        Self::App(Box::new(self), Box::new(arg))
    }

    pub fn apply(self, slots: std::ops::Range<usize>) -> Self {
        slots.fold(self, |term, slot| term.app(Self::Var(slot)))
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
