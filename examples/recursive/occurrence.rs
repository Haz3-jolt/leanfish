use self::Failure::{Nonuniform, Unsupported};
use super::syntax::{Node, Term};

#[derive(Clone, Copy)]
pub struct FamilyShape<'a> {
    pub owner: usize,
    pub levels: &'a [usize],
    pub parameters: &'a [Option<usize>],
    pub indices: usize,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Failure {
    Negative,
    RecursiveIndex,
    Nonuniform,
    Unsupported(&'static str),
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct Neutral {
    head: usize,
    argument: Option<usize>,
}

impl Neutral {
    fn term(self, slot: impl Fn(usize) -> usize) -> Term {
        let head = Term::Var(slot(self.head));
        match self.argument {
            Some(arg) => head.app(Term::Var(slot(arg))),
            None => head,
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct Occurrence {
    parameters: usize,
    outer: usize,
    binders: [Neutral; 4],
    count: usize,
    indices: [Neutral; 2],
    arity: usize,
}

impl Occurrence {
    pub fn domains(&self) -> Vec<Term> {
        self.binders[..self.count]
            .iter()
            .map(|domain| domain.term(|slot| slot))
            .collect()
    }

    fn pointwise(&self, mut head: Term, field: usize, depth: usize, lambda: bool) -> Term {
        let slot = |source: usize| {
            if source < self.parameters {
                source
            } else if source < self.outer {
                field - (self.outer - source)
            } else {
                depth + (source - self.outer)
            }
        };
        for index in &self.indices[..self.arity] {
            head = head.app(index.term(slot));
        }
        let mut body = head.app(Term::Var(field).apply(depth..depth + self.count));
        for domain in self.binders[..self.count].iter().rev() {
            let domain = Box::new(domain.term(slot));
            body = if lambda {
                Term::Lam(domain, Box::new(body))
            } else {
                Term::Pi(domain, Box::new(body))
            };
        }
        body
    }

    pub fn induction_hypothesis(&self, motive: usize, field: usize, depth: usize) -> Option<Term> {
        if motive < self.parameters
            || field.checked_sub(self.outer - self.parameters)? <= motive
            || field >= depth
        {
            return None;
        }
        depth.checked_add(self.count)?;
        Some(self.pointwise(Term::Var(motive), field, depth, false))
    }

    pub(super) fn recursive_call(&self, call: Term, field: usize, depth: usize) -> Term {
        self.pointwise(call, field, depth, true)
    }
}

#[derive(Clone, Copy)]
pub(super) enum View {
    Family(bool),
    Var(usize),
    App(usize, usize),
    Pi(usize, usize),
    Sort,
    Other,
}

struct Walk<Lookup> {
    node: Lookup,
    budget: usize,
}

impl<Lookup: Fn(usize) -> View> Walk<Lookup> {
    fn read(&mut self, id: usize) -> Result<View, Failure> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or(Unsupported("occurrence bound"))?;
        Ok((self.node)(id))
    }

    fn contains_family(&mut self, mut id: usize) -> Result<bool, Failure> {
        let mut pending = [0; 16];
        let mut size = 0;
        loop {
            match self.read(id)? {
                View::Var(_) | View::Sort => {
                    if size == 0 {
                        return Ok(false);
                    }
                    size -= 1;
                    id = pending[size];
                }
                View::Family(_) => return Ok(true),
                View::App(left, right) | View::Pi(left, right) => {
                    if size == pending.len() {
                        return Err(Unsupported("occurrence stack"));
                    }
                    pending[size] = right;
                    size += 1;
                    id = left;
                }
                _ => return Err(Unsupported("occurrence normalization")),
            }
        }
    }

    fn variable(&mut self, id: usize, depth: usize) -> Result<usize, Failure> {
        match self.read(id)? {
            View::Var(index) if index < depth => Ok(depth - 1 - index),
            _ => Err(Unsupported("expected scoped variable")),
        }
    }

    fn neutral(&mut self, id: usize, depth: usize) -> Result<Neutral, Failure> {
        let (head, argument) = match self.read(id)? {
            View::App(head, arg) => (head, Some(self.variable(arg, depth)?)),
            _ => (id, None),
        };
        Ok(Neutral {
            head: self.variable(head, depth)?,
            argument,
        })
    }
}

pub fn classify_occurrence(
    nodes: &[Node],
    root: usize,
    shape: FamilyShape<'_>,
    prior_fields: usize,
    budget: usize,
) -> Result<Option<Occurrence>, Failure> {
    classify(root, shape, prior_fields, budget, |id| {
        match nodes.get(id) {
            Some(Node::Var(index)) => View::Var(*index),
            Some(Node::Const(name, levels)) if *name == shape.owner => {
                View::Family(levels == shape.levels)
            }
            Some(Node::App(head, arg)) => View::App(*head, *arg),
            Some(Node::Pi(domain, body)) => View::Pi(*domain, *body),
            Some(Node::Sort(_)) => View::Sort,
            _ => View::Other,
        }
    })
}

pub(super) fn classify(
    mut root: usize,
    shape: FamilyShape<'_>,
    prior_fields: usize,
    budget: usize,
    node: impl Fn(usize) -> View,
) -> Result<Option<Occurrence>, Failure> {
    let parameters = shape.parameters.len();
    if parameters > 2 || prior_fields > 8 || shape.indices > 2 {
        return Err(Unsupported("occurrence context"));
    }
    let outer = parameters + prior_fields;
    let mut walk = Walk {
        node,
        budget: budget.min(64),
    };
    let mut binders = [Neutral::default(); 4];
    let mut count = 0;
    while let View::Pi(domain, body) = walk.read(root)? {
        if count == binders.len() {
            return Err(Unsupported("function telescope"));
        }
        if walk.contains_family(domain)? {
            return Err(Failure::Negative);
        }
        let binder = walk.neutral(domain, outer + count)?;
        let typed = match (shape.parameters.get(binder.head), binder.argument) {
            (Some(None), None) => true,
            (Some(Some(base)), Some(arg)) => {
                *base < binder.head
                    && arg >= outer
                    && binders[arg - outer].head == *base
                    && binders[arg - outer].argument.is_none()
            }
            _ => false,
        };
        if !typed {
            return Err(Unsupported("function domain"));
        }
        binders[count] = binder;
        count += 1;
        root = body;
    }
    let depth = outer + count;
    let mut args = [0; 4];
    let mut start = args.len();
    while let View::App(head, arg) = walk.read(root)? {
        start = start
            .checked_sub(1)
            .ok_or(Unsupported("occurrence spine"))?;
        args[start] = arg;
        root = head;
    }
    let args = &args[start..];
    match walk.read(root)? {
        View::Family(levels_match) => {
            if !levels_match || args.len() != parameters + shape.indices {
                return Err(Nonuniform);
            }
        }
        View::Var(index) if index < depth => {
            for &arg in args {
                walk.variable(arg, depth)?;
            }
            return Ok(None);
        }
        _ => return Err(Unsupported("field type")),
    }
    let mut indices = [Neutral::default(); 2];
    for (position, &arg) in args.iter().enumerate() {
        if position < parameters {
            match walk.read(arg)? {
                View::Var(index) if index == depth - 1 - position => (),
                View::Var(_) => return Err(Nonuniform),
                _ => return Err(Unsupported("nested field")),
            }
        } else {
            if walk.contains_family(arg)? {
                return Err(Failure::RecursiveIndex);
            }
            indices[position - parameters] = walk.neutral(arg, depth)?;
        }
    }
    Ok(Some(Occurrence {
        parameters,
        outer,
        binders,
        count,
        indices,
        arity: shape.indices,
    }))
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(4)]
fn higher_order_ih_preserves_bindings() {
    let prior: usize = kani::any();
    let minors: usize = kani::any();
    let previous_ihs: usize = kani::any();
    kani::assume(prior >= 1 && prior <= 7 && minors <= 7 && previous_ihs <= prior);
    let outer = 2 + prior;
    let var = |head| Neutral {
        head,
        argument: None,
    };
    let witness = Occurrence {
        parameters: 2,
        outer,
        binders: [
            var(0),
            Neutral {
                head: 1,
                argument: Some(outer),
            },
            var(0),
            var(0),
        ],
        count: 2,
        indices: [var(outer), var(outer - 1)],
        arity: 2,
    };
    let field = 3 + minors + prior;
    let depth = field + 1 + previous_ihs;
    let ih = witness.induction_hypothesis(2, field, depth).unwrap();
    let Term::Pi(first, rest) = &ih else { panic!() };
    let Term::Pi(second, body) = &**rest else {
        panic!()
    };
    let Term::App(family, local) = &**second else {
        panic!()
    };
    let Term::App(indexed, value) = &**body else {
        panic!()
    };
    let Term::App(partial, outer) = &**indexed else {
        panic!()
    };
    let Term::App(motive, index) = &**partial else {
        panic!()
    };
    let Term::App(applied, last) = &**value else {
        panic!()
    };
    let Term::App(function, initial) = &**applied else {
        panic!()
    };
    assert!(matches!(**first, Term::Var(0)));
    assert!(matches!(**family, Term::Var(1)));
    assert!(matches!(**local, Term::Var(slot) if slot == depth));
    assert!(matches!(**motive, Term::Var(2)));
    assert!(matches!(**index, Term::Var(slot) if slot == depth));
    assert!(matches!(**outer, Term::Var(slot) if slot == field - 1));
    assert!(matches!(**function, Term::Var(slot) if slot == field));
    assert!(matches!(**initial, Term::Var(slot) if slot == depth));
    assert!(matches!(**last, Term::Var(slot) if slot == depth + 1));
    std::mem::forget(ih);
    kani::cover!(minors == 1 && prior == 2 && previous_ihs == 1);
}
