#[path = "term.rs"]
mod term;

use leanfish::CheckError::{self, Unsupported};
pub use term::{Call, Head, Term};
use term::{Scope, exchange, lift, parameter};

type Result<T> = std::result::Result<T, CheckError>;
const LIMIT: CheckError = Unsupported("auxiliary transformation bound");
const MISMATCH: CheckError = Unsupported("unmatched auxiliary occurrence");
const MAX_DEPTH: usize = 48;
const MAX_ENTRIES: usize = 64;
const WORK_LIMIT: usize = 4096;

pub struct Origin {
    pub member: u32,
    pub parameters: Vec<Term>,
    pub levels: Vec<u32>,
}

pub struct Decl {
    pub name: u32,
    pub owner: Option<u32>,
    pub body: Term,
}

pub struct Block {
    pub parameters: usize,
    pub levels: Vec<u32>,
    pub declarations: Vec<Decl>,
}

pub struct OccurrenceView<'a> {
    pub origin: &'a Origin,
    pub block: Option<&'a Block>,
    pub member: u32,
    pub uniform: &'a [Term],
    pub site: Term,
    pub locals: usize,
}

pub struct Auxiliary {
    pub name: Head,
    pub owner: Option<Head>,
    pub ty: Term,
}

struct Entry<'a> {
    head: Head,
    block: &'a Block,
    decl: &'a Decl,
    uniform: &'a [Term],
    arity: usize,
}

pub struct Specialization<'a> {
    origin: &'a Origin,
    entries: Vec<Entry<'a>>,
    pub declarations: Vec<Auxiliary>,
}

enum Action<'a> {
    Lift {
        parameters: usize,
        by: usize,
    },
    Instantiate {
        parameters: usize,
        uniform: &'a [Term],
    },
    Forward(&'a Specialization<'a>),
    Restore(&'a Specialization<'a>),
}

struct Budget(usize);

impl Budget {
    fn charge(&mut self, amount: usize) -> Result<()> {
        self.0 = self.0.checked_sub(amount).ok_or(LIMIT)?;
        Ok(())
    }
}

impl Action<'_> {
    fn walk(&self, term: &Term, locals: usize, depth: usize, budget: &mut Budget) -> Result<Term> {
        if depth > MAX_DEPTH || locals > MAX_DEPTH {
            return Err(LIMIT);
        }
        budget.charge(1)?;
        Ok(match term {
            Term::Sort(level) => Term::Sort(*level),
            Term::Var(index) => match self {
                Self::Lift { parameters, by } => {
                    Term::Var(lift(*index, locals, *parameters, *by).ok_or(MISMATCH)?)
                }
                Self::Instantiate {
                    parameters,
                    uniform,
                } if *index >= locals => {
                    let slot = parameter(*index, locals, uniform.len()).ok_or(MISMATCH)?;
                    Self::Lift {
                        parameters: *parameters,
                        by: locals,
                    }
                    .walk(&uniform[slot], 0, depth, budget)?
                }
                Self::Instantiate { .. } => Term::Var(*index),
                Self::Forward(plan) | Self::Restore(plan) => Term::Var(
                    lift(*index, locals, plan.origin.parameters.len(), 0).ok_or(MISMATCH)?,
                ),
            },
            Term::Pi(domain, body) | Term::Lam(domain, body) => {
                let domain = Box::new(self.walk(domain, locals, depth + 1, budget)?);
                let body = Box::new(self.walk(body, locals + 1, depth + 1, budget)?);
                if matches!(term, Term::Pi(..)) {
                    Term::Pi(domain, body)
                } else {
                    Term::Lam(domain, body)
                }
            }
            Term::Call(input) => {
                budget.charge(input.levels.len())?;
                let (mut output, tail) = match self {
                    Self::Forward(plan) | Self::Restore(plan) => {
                        plan.translate(input, locals, matches!(self, Self::Restore(_)), budget)?
                    }
                    _ if matches!(input.head, Head::Auxiliary(_)) => return Err(MISMATCH),
                    _ => unchanged(input),
                };
                for argument in tail {
                    output
                        .args
                        .push(self.walk(argument, locals, depth + 1, budget)?);
                }
                Term::Call(output)
            }
        })
    }
}

fn unchanged(input: &Call<Term>) -> (Call<Term>, &[Term]) {
    (
        Call {
            head: input.head.clone(),
            levels: input.levels.clone(),
            args: vec![],
        },
        &input.args,
    )
}

impl Specialization<'_> {
    pub fn forward(&self, input: &Term, locals: usize) -> Result<Term> {
        Action::Forward(self).walk(input, locals, 0, &mut Budget(WORK_LIMIT))
    }

    pub fn restore(&self, input: &Term, locals: usize) -> Result<Term> {
        Action::Restore(self).walk(input, locals, 0, &mut Budget(WORK_LIMIT))
    }

    fn translate<'a>(
        &self,
        input: &'a Call<Term>,
        locals: usize,
        inverse: bool,
        budget: &mut Budget,
    ) -> Result<(Call<Term>, &'a [Term])> {
        let mut required = matches!(input.head, Head::Auxiliary(_));
        let count = self.origin.parameters.len();
        for entry in &self.entries {
            let original = Head::Original(entry.decl.name);
            let expected = if inverse { &entry.head } else { &original };
            if &input.head != expected {
                continue;
            }
            required = true;
            budget.charge(count + self.origin.levels.len() + entry.block.levels.len())?;
            let lift = Action::Lift {
                parameters: count,
                by: locals,
            };
            let source = Call {
                head: original,
                levels: entry.block.levels.clone(),
                args: entry
                    .uniform
                    .iter()
                    .map(|arg| lift.walk(arg, 0, 0, budget))
                    .collect::<Result<_>>()?,
            };
            let target = Call {
                head: entry.head.clone(),
                levels: self.origin.levels.clone(),
                args: (locals..locals + count).rev().map(Term::Var).collect(),
            };
            let (from, to) = if inverse {
                (target, source)
            } else {
                (source, target)
            };
            if let Some(result) = exchange(input, &from, to, entry.arity) {
                return Ok(result);
            }
        }
        if required {
            Err(MISMATCH)
        } else {
            Ok(unchanged(input))
        }
    }
}

fn telescope(mut body: &Term) -> Result<(usize, &Term)> {
    let mut arity = 0;
    while let Term::Pi(_, rest) = body {
        arity += 1;
        if arity > MAX_DEPTH {
            return Err(LIMIT);
        }
        body = rest;
    }
    Ok((arity, body))
}

impl<'a> Specialization<'a> {
    fn reserve(
        &mut self,
        view: &OccurrenceView<'a>,
        scope: &Scope,
        budget: &mut Budget,
    ) -> Result<Head> {
        let origin = self.origin;
        let block = view.block.ok_or(Unsupported("missing checked container"))?;
        if !std::ptr::eq(origin, view.origin)
            || block.parameters != view.uniform.len()
            || block.parameters == 0
        {
            return Err(MISMATCH);
        }
        if block.parameters > MAX_DEPTH
            || block.levels.len() > MAX_DEPTH
            || block.declarations.len() > MAX_ENTRIES
        {
            return Err(LIMIT);
        }
        for arg in view.uniform {
            Action::Lift {
                parameters: origin.parameters.len(),
                by: 0,
            }
            .walk(arg, 0, 0, budget)?;
        }
        let mut selected = None;
        for decl in &block.declarations {
            if decl.name == origin.member {
                return Err(MISMATCH);
            }
            let existing = self.entries.iter().find(|entry| {
                entry.decl.name == decl.name
                    && entry.block.levels == block.levels
                    && entry.uniform == view.uniform
            });
            let head = if let Some(entry) = existing {
                if !std::ptr::eq(entry.decl, decl) {
                    return Err(MISMATCH);
                }
                entry.head.clone()
            } else {
                if self.entries.len() >= MAX_ENTRIES {
                    return Err(LIMIT);
                }
                let head = scope.head(self.entries.len());
                self.entries.push(Entry {
                    head: head.clone(),
                    block,
                    decl,
                    uniform: view.uniform,
                    arity: telescope(&decl.body)?.0,
                });
                head
            };
            if decl.name == view.member && decl.owner.is_none() {
                selected = Some(head);
            }
        }
        selected.ok_or(MISMATCH)
    }

    fn derive(&self, entry: &Entry<'_>, budget: &mut Budget) -> Result<Auxiliary> {
        let origin = self.origin;
        let instantiate = Action::Instantiate {
            parameters: origin.parameters.len(),
            uniform: entry.uniform,
        };
        let body = instantiate.walk(&entry.decl.body, 0, 0, budget)?;
        let mut ty = Action::Forward(self).walk(&body, 0, 0, budget)?;
        let owner = match (entry.decl.owner, telescope(&ty)?.1) {
            (None, Term::Sort(_)) => None,
            (Some(name), Term::Call(result))
                if self.entries.iter().any(|candidate| {
                    candidate.head == result.head
                        && candidate.decl.name == name
                        && candidate.decl.owner.is_none()
                        && std::ptr::eq(candidate.block, entry.block)
                        && candidate.uniform == entry.uniform
                }) =>
            {
                Some(result.head.clone())
            }
            _ => return Err(MISMATCH),
        };
        for (parameters, domain) in origin.parameters.iter().enumerate().rev() {
            let domain = Action::Lift { parameters, by: 0 }.walk(domain, 0, 0, budget)?;
            ty = Term::Pi(Box::new(domain), Box::new(ty));
        }
        Ok(Auxiliary {
            name: entry.head.clone(),
            owner,
            ty,
        })
    }
}

pub fn specialize<'a>(views: &[OccurrenceView<'a>]) -> Result<Specialization<'a>> {
    let origin = views
        .first()
        .ok_or(Unsupported("missing classifier evidence"))?
        .origin;
    if views.len() > MAX_ENTRIES
        || origin.parameters.len() > MAX_DEPTH
        || origin.levels.len() > MAX_DEPTH
    {
        return Err(LIMIT);
    }
    let mut budget = Budget(WORK_LIMIT);
    let scope = Scope::default();
    let mut plan = Specialization {
        origin,
        entries: vec![],
        declarations: vec![],
    };
    let mut sites = Vec::new();
    for view in views {
        sites.push(plan.reserve(view, &scope, &mut budget)?);
    }
    for (view, expected) in views.iter().zip(sites) {
        let site = Action::Forward(&plan).walk(&view.site, view.locals, 0, &mut budget)?;
        if !matches!(site, Term::Call(call) if call.head == expected) {
            return Err(MISMATCH);
        }
    }
    for entry in &plan.entries {
        plan.declarations.push(plan.derive(entry, &mut budget)?);
    }
    Ok(plan)
}
