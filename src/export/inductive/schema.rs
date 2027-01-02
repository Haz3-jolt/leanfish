use super::super::recursive::variable;
use super::super::{Arena, Expr, ExprId, Level, LevelId, NameId};
use super::formation::{Branch, Check, Family, Group, Occurrence};
use crate::CheckError::{self, Invalid, Unsupported};
use crate::Declarations;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashSet};

#[cfg(kani)]
mod proofs;

const MISMATCH: CheckError = Invalid("inductive eliminator or rule");
const WORK_LIMIT: CheckError = Unsupported("inductive work limit");

pub(super) struct Terms<'a> {
    pub arena: &'a Arena,
    remaining: Cell<usize>,
    flat_visits: RefCell<BTreeMap<u32, u64>>,
    pending_copies: RefCell<Vec<ExprId>>,
}

struct Prefix<'a> {
    domains: &'a [ExprId],
    copies: HashSet<(usize, u32)>,
}

impl<'a> Prefix<'a> {
    fn new(domains: &'a [ExprId]) -> Self {
        Self {
            domains,
            copies: HashSet::new(),
        }
    }

    fn same_domain(arena: &Arena, expected: ExprId, actual: ExprId) -> bool {
        let same_node = |left, right| {
            left == right
                || match arena.get(left) {
                    Expr::Const { levels, .. } if !levels.is_empty() => false,
                    Expr::Let { .. } | Expr::Proj { .. } => false,
                    node => node == arena.get(right),
                }
        };
        same_node(expected, actual)
            || matches!(
                (arena.get(expected), arena.get(actual)),
                (Expr::App { function, argument }, Expr::App { function: head, argument: arg })
                    if same_node(*function, *head) && same_node(*argument, *arg)
            )
    }

    fn check(&mut self, terms: &Terms, actual: &[ExprId]) -> Check<()> {
        require(self.domains.len() == actual.len())?;
        if self.domains == actual {
            return Ok(());
        }
        let mut slots = Vec::with_capacity(actual.len());
        for (depth, &other) in actual.iter().enumerate() {
            let expected = self.domains[depth];
            let key = (depth, other.index());
            if !Self::same_domain(terms.arena, expected, other) && !self.copies.contains(&key) {
                terms.copy(expected, other, &slots, depth)?;
                self.copies.insert(key);
            }
            slots.push(depth);
        }
        Ok(())
    }
}

fn require(condition: bool) -> Check<()> {
    condition.then_some(()).ok_or(MISMATCH)
}

fn relocated(index: usize, locals: usize, slots: &[usize], depth: usize) -> Option<usize> {
    if index < locals {
        return Some(index);
    }
    let slot = slots.len().checked_sub(index - locals)?.checked_sub(1)?;
    depth
        .checked_sub(slots[slot])?
        .checked_sub(1)?
        .checked_add(locals)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn binder_relocation() {
    let slots: [usize; 4] = kani::any();
    let count: usize = kani::any();
    let locals: usize = kani::any();
    let depth: usize = kani::any();
    let index: usize = kani::any();
    kani::assume(count <= 4 && locals <= 8 && depth <= 32);
    let mut expected = (index < locals).then_some(index);
    for (offset, &slot) in slots[..count].iter().rev().enumerate() {
        if index == locals + offset && slot < depth {
            expected = Some(locals + depth - 1 - slot);
        }
    }
    assert_eq!(relocated(index, locals, &slots[..count], depth), expected);
    kani::cover!(count == 4 && index >= locals && expected.is_some() && expected != Some(index));
    kani::cover!(index == usize::MAX && expected.is_none());
}

fn telescope<'a>(
    mut head: ExprId,
    lambda: bool,
    read: impl Fn(ExprId) -> Check<&'a Expr>,
) -> Check<(Vec<ExprId>, ExprId)> {
    let mut domains = Vec::new();
    loop {
        let (domain, body) = match *read(head)? {
            Expr::Pi { domain, body } if !lambda => (domain, body),
            Expr::Lam { domain, body } if lambda => (domain, body),
            _ => return Ok((domains, head)),
        };
        domains.push(domain);
        head = body;
    }
}

impl<'a> Terms<'a> {
    pub fn new(arena: &'a Arena) -> Self {
        Self {
            arena,
            remaining: Cell::new(2_000_000),
            flat_visits: RefCell::default(),
            pending_copies: RefCell::default(),
        }
    }

    fn step(&self) -> Check<()> {
        self.remaining
            .set(self.remaining.get().checked_sub(1).ok_or(WORK_LIMIT)?);
        Ok(())
    }

    fn flat_step(&self, id: ExprId) -> Check<()> {
        let mut visits = self.flat_visits.borrow_mut();
        let word = visits.entry(id.index() / u64::BITS).or_default();
        let bit = 1 << (id.index() % u64::BITS);
        if *word & bit != 0 {
            self.step()?;
        }
        *word |= bit;
        Ok(())
    }

    pub fn mentions(&self, root: ExprId, group: &Declarations) -> Check<bool> {
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            self.step()?;
            match *self.arena.get(id) {
                Expr::Const { name, .. } if group.contains_key(&name) => return Ok(true),
                Expr::Pi { domain, body } | Expr::Lam { domain, body } => {
                    stack.extend([domain, body])
                }
                Expr::App { function, argument } => stack.extend([function, argument]),
                Expr::Let { ty, value, body } => stack.extend([ty, value, body]),
                Expr::Proj {
                    owner, receiver, ..
                } => {
                    if group.contains_key(&owner) {
                        return Ok(true);
                    }
                    stack.push(receiver);
                }
                Expr::Text(_)
                | Expr::Nat(_)
                | Expr::Const { .. }
                | Expr::BVar(_)
                | Expr::Sort(_) => (),
            }
        }
        Ok(false)
    }

    pub fn telescope(&self, head: ExprId, lambda: bool) -> Check<(Vec<ExprId>, ExprId)> {
        telescope(head, lambda, |id| {
            self.flat_step(id)?;
            Ok(self.arena.get(id))
        })
    }

    pub fn spine(&self, mut head: ExprId) -> Check<(ExprId, Vec<ExprId>)> {
        let mut args = Vec::new();
        while let Expr::App { function, argument } = *self.arena.get(head) {
            self.flat_step(head)?;
            args.push(argument);
            head = function;
        }
        args.reverse();
        Ok((head, args))
    }

    pub fn variable(&self, actual: ExprId, slot: usize, depth: usize) -> Check<()> {
        require(variable(self.arena, actual, slot, depth))
    }

    pub fn levels(&self, levels: &[LevelId], params: &[NameId]) -> Check<()> {
        require(levels.len() == params.len())?;
        for (&level, &param) in levels.iter().zip(params) {
            require(
                matches!(self.arena.levels.get(level), Some(Level::Param(name)) if name == param),
            )?;
        }
        Ok(())
    }

    fn constant(&self, id: ExprId, expected: NameId, params: &[NameId]) -> Check<()> {
        let Expr::Const { name, levels } = self.arena.get(id) else {
            return Err(MISMATCH);
        };
        self.instance(*name, levels, expected, params)
    }

    fn instance(
        &self,
        name: NameId,
        levels: &[LevelId],
        expected: NameId,
        params: &[NameId],
    ) -> Check<()> {
        require(name == expected)?;
        self.levels(levels, params)
    }

    pub fn same_level(&self, left: LevelId, right: LevelId) -> Check<()> {
        if left == right {
            return Ok(());
        }
        let mut pending = vec![(left, right)];
        let mut seen = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            self.step()?;
            if left == right || !seen.insert((left, right)) {
                continue;
            }
            match (self.arena.levels.get(left), self.arena.levels.get(right)) {
                (Some(Level::Param(name)), Some(Level::Param(other))) => require(name == other)?,
                (Some(Level::Succ(base)), Some(Level::Succ(other))) => pending.push((base, other)),
                (Some(Level::Max(lhs, rhs)), Some(Level::Max(first, second)))
                | (Some(Level::IMax(lhs, rhs)), Some(Level::IMax(first, second))) => {
                    pending.extend([(lhs, first), (rhs, second)])
                }
                _ => return Err(MISMATCH),
            }
        }
        Ok(())
    }

    fn copy(&self, original: ExprId, actual: ExprId, slots: &[usize], depth: usize) -> Check<()> {
        let mut stack = vec![(original, actual, 0)];
        while let Some((source, target, locals)) = stack.pop() {
            self.step()?;
            match (self.arena.get(source), self.arena.get(target)) {
                (Expr::BVar(index), Expr::BVar(other)) => {
                    require(relocated(*index, locals, slots, depth) == Some(*other))?
                }
                (
                    Expr::Pi { domain, body },
                    Expr::Pi {
                        domain: ty,
                        body: rest,
                    },
                )
                | (
                    Expr::Lam { domain, body },
                    Expr::Lam {
                        domain: ty,
                        body: rest,
                    },
                ) => stack.extend([(*domain, *ty, locals), (*body, *rest, locals + 1)]),
                (
                    Expr::App { function, argument },
                    Expr::App {
                        function: head,
                        argument: arg,
                    },
                ) => stack.extend([(*function, *head, locals), (*argument, *arg, locals)]),
                (
                    Expr::Let { ty, value, body },
                    Expr::Let {
                        ty: other,
                        value: term,
                        body: rest,
                    },
                ) => {
                    self.pending_copies.borrow_mut().push(target);
                    stack.extend([
                        (*ty, *other, locals),
                        (*value, *term, locals),
                        (*body, *rest, locals + 1),
                    ]);
                }
                (
                    Expr::Proj {
                        owner,
                        index,
                        receiver,
                    },
                    Expr::Proj {
                        owner: family,
                        index: field,
                        receiver: other,
                    },
                ) if owner == family && index == field => {
                    self.pending_copies.borrow_mut().push(target);
                    stack.push((*receiver, *other, locals));
                }
                (Expr::Nat(left), Expr::Nat(right)) => require(left == right)?,
                (Expr::Text(left), Expr::Text(right)) => require(left == right)?,
                (Expr::Sort(level), Expr::Sort(other)) => self.same_level(*level, *other)?,
                (
                    Expr::Const { name, levels },
                    Expr::Const {
                        name: other,
                        levels: args,
                    },
                ) => {
                    require(name == other && levels.len() == args.len())?;
                    for (&level, &argument) in levels.iter().zip(args) {
                        self.step()?;
                        self.same_level(level, argument)?;
                    }
                }
                _ => return Err(MISMATCH),
            }
        }
        Ok(())
    }

    fn domains(
        &self,
        source: &[ExprId],
        actual: &[ExprId],
        mut slots: Vec<usize>,
        start: usize,
    ) -> Check<Vec<usize>> {
        require(source.len() == actual.len())?;
        for (offset, (&domain, &other)) in source.iter().zip(actual).enumerate() {
            self.copy(domain, other, &slots, start + offset)?;
            slots.push(start + offset);
        }
        Ok(slots)
    }

    fn variables(
        &self,
        args: &[ExprId],
        slots: impl Iterator<Item = usize>,
        depth: usize,
    ) -> Check<()> {
        let mut expected = slots;
        for &arg in args {
            self.variable(arg, expected.next().ok_or(MISMATCH)?, depth)?;
        }
        require(expected.next().is_none())
    }

    fn applied(
        &self,
        group: &Group,
        term: ExprId,
        name: NameId,
        slots: &[usize],
        depth: usize,
    ) -> Check<()> {
        let (head, args) = self.spine(term)?;
        self.constant(head, name, &group.levels)?;
        self.variables(&args, slots.iter().copied(), depth)
    }

    fn motive(
        &self,
        group: &Group,
        owner: usize,
        domains: &[ExprId],
        body: ExprId,
        start: usize,
        major: bool,
    ) -> Check<()> {
        let family = &group.families[owner];
        let (&input, indices) = domains.split_last().ok_or(MISMATCH)?;
        let slots = self.domains(&family.indices, indices, group.slots(), start)?;
        let depth = start + indices.len();
        self.applied(group, input, family.name, &slots, depth)?;
        if major {
            let (head, args) = self.spine(body)?;
            self.variable(head, group.parameters.len() + owner, depth + 1)?;
            self.variables(&args, start..=depth, depth + 1)
        } else {
            let Expr::Sort(level) = *self.arena.get(body) else {
                return Err(MISMATCH);
            };
            match group.target {
                Some(name) => self.levels(&[level], &[name]),
                None => require(level == LevelId::ZERO),
            }
        }
    }

    fn conclusion(
        &self,
        term: ExprId,
        indices: &[ExprId],
        slots: &[usize],
        depth: usize,
    ) -> Check<(ExprId, Vec<ExprId>, ExprId)> {
        let (head, mut args) = self.spine(term)?;
        let major = args.pop().ok_or(MISMATCH)?;
        let start = args.len().checked_sub(indices.len()).ok_or(MISMATCH)?;
        for (&source, &actual) in indices.iter().zip(&args[start..]) {
            self.copy(source, actual, slots, depth)?;
        }
        args.truncate(start);
        Ok((head, args, major))
    }

    fn hypothesis(
        &self,
        group: &Group,
        occ: &Occurrence,
        term: ExprId,
        fields: &[usize],
        start: usize,
        call: bool,
    ) -> Check<()> {
        let (domains, body) = self.telescope(term, call)?;
        let field = group.parameters.len() + occ.field;
        let slots = self.domains(&occ.arguments, &domains, fields[..field].to_vec(), start)?;
        let depth = start + domains.len();
        let (head, prefix, major) = self.conclusion(body, &occ.indices, &slots, depth)?;
        if call {
            let rec = &group.families[occ.family].rec;
            self.constant(head, rec.name, &rec.params)?;
            self.variables(&prefix, 0..group.prefix(), depth)?;
        } else {
            require(prefix.is_empty())?;
            self.variable(head, group.parameters.len() + occ.family, depth)?;
        }
        let (function, args) = self.spine(major)?;
        self.variable(function, fields[field], depth)?;
        self.variables(&args, start..depth, depth)
    }

    fn minor(
        &self,
        group: &Group,
        owner: usize,
        branch: &Branch,
        term: ExprId,
        start: usize,
    ) -> Check<()> {
        let (domains, body) = self.telescope(term, false)?;
        let (fields, hypotheses) = domains
            .split_at_checked(branch.fields.len())
            .ok_or(MISMATCH)?;
        let slots = self.domains(&branch.fields, fields, group.slots(), start)?;
        require(hypotheses.len() == branch.recursive.len())?;
        for (offset, (occ, &term)) in branch.recursive.iter().zip(hypotheses).enumerate() {
            self.hypothesis(
                group,
                occ,
                term,
                &slots,
                start + fields.len() + offset,
                false,
            )?;
        }
        let depth = start + domains.len();
        let (head, args, major) = self.conclusion(body, &branch.indices, &slots, depth)?;
        require(args.is_empty())?;
        self.variable(head, group.parameters.len() + owner, depth)?;
        self.applied(group, major, branch.signature.name, &slots, depth)
    }

    fn rule(
        &self,
        group: &Group,
        branch: &Branch,
        minor: usize,
        prefix: &mut Prefix,
        rhs: ExprId,
    ) -> Check<()> {
        let (domains, body) = self.telescope(rhs, true)?;
        let start = prefix.domains.len();
        let (common, fields) = domains.split_at_checked(start).ok_or(MISMATCH)?;
        prefix.check(self, common)?;
        let slots = self.domains(&branch.fields, fields, group.slots(), start)?;
        let depth = domains.len();
        let (head, args) = self.spine(body)?;
        let calls = self.rule_application(head, &args, minor, start, depth)?;
        require(calls.len() == branch.recursive.len())?;
        for (occ, &call) in branch.recursive.iter().zip(calls) {
            self.hypothesis(group, occ, call, &slots, depth, true)?;
        }
        Ok(())
    }

    fn rule_application<'b>(
        &self,
        head: ExprId,
        args: &'b [ExprId],
        minor: usize,
        prefix: usize,
        depth: usize,
    ) -> Check<&'b [ExprId]> {
        self.variable(head, minor, depth)?;
        let fields = depth.checked_sub(prefix).ok_or(MISMATCH)?;
        let (values, calls) = args.split_at_checked(fields).ok_or(MISMATCH)?;
        self.variables(values, prefix..depth, depth)?;
        Ok(calls)
    }

    pub fn eliminators(self, group: &Group) -> Check<()> {
        let params = group.parameters.len();
        for (owner, family) in group.families.iter().enumerate() {
            let (domains, result) = self.telescope(family.rec.ty, false)?;
            let (prefix, tail) = domains.split_at_checked(group.prefix()).ok_or(MISMATCH)?;
            Prefix::new(&group.parameters).check(&self, &prefix[..params])?;
            for index in 0..group.families.len() {
                let slot = params + index;
                let (indices, target) = self.telescope(prefix[slot], false)?;
                self.motive(group, index, &indices, target, slot, false)?;
            }
            let mut slot = first_minor(params, group.families.len());
            let mut rule_prefix = Prefix::new(prefix);
            for (index, member) in group.families.iter().enumerate() {
                for branch in &member.branches {
                    self.minor(group, index, branch, prefix[slot], slot)?;
                    if index == owner
                        && let Some(rhs) = branch.rhs
                    {
                        self.rule(group, branch, slot, &mut rule_prefix, rhs)?;
                    }
                    slot += 1;
                }
            }
            self.motive(group, owner, tail, result, slot, true)?;
        }
        for target in self.pending_copies.into_inner() {
            self.arena.checked(target);
        }
        Ok(())
    }
}

fn first_minor(parameters: usize, motives: usize) -> usize {
    parameters + motives
}

#[test]
fn flat_walks_charge_shared_tails() {
    let mut arena = Arena::default();
    let domain = arena.push(0, Expr::Sort(LevelId::ZERO)).unwrap();
    let mut function = domain;
    for index in 1..=64 {
        function = arena
            .push(
                index,
                Expr::App {
                    function,
                    argument: domain,
                },
            )
            .unwrap();
    }
    let body = domain;
    let product = arena.push(65, Expr::Pi { domain, body }).unwrap();
    let terms = Terms::new(&arena);
    terms.remaining.set(0);
    assert_eq!(terms.spine(function), Ok((domain, vec![domain; 64])));
    assert_eq!(terms.telescope(product, false), Ok((vec![domain], domain)));
    terms.remaining.set(63);
    assert_eq!(terms.spine(function), Err(WORK_LIMIT));
    terms.remaining.set(1);
    assert_eq!(terms.telescope(product, false), Err(WORK_LIMIT));
}

#[test]
fn prefix_sorts_compare_levels_when_ids_differ() {
    let mut arena = Arena::default();
    let one = arena.levels.push(1, Level::Succ(LevelId::ZERO)).unwrap();
    let other = arena.levels.push(2, Level::Succ(LevelId::ZERO)).unwrap();
    let expected = arena.push(0, Expr::Sort(one)).unwrap();
    let fresh = arena.push(1, Expr::Sort(one)).unwrap();
    let equivalent = arena.push(2, Expr::Sort(other)).unwrap();
    let prop = arena.push(3, Expr::Sort(LevelId::ZERO)).unwrap();
    let terms = Terms::new(&arena);
    let domains = [expected];
    let mut prefix = Prefix::new(&domains);
    terms.remaining.set(0);
    prefix.check(&terms, &[fresh]).unwrap();
    assert_eq!(prefix.check(&terms, &[equivalent]), Err(WORK_LIMIT));
    terms.remaining.set(5);
    prefix.check(&terms, &[equivalent]).unwrap();
    assert_eq!(prefix.check(&terms, &[prop]), Err(MISMATCH));
}

impl Group {
    fn slots(&self) -> Vec<usize> {
        (0..self.parameters.len()).collect()
    }

    fn prefix(&self) -> usize {
        first_minor(self.parameters.len(), self.families.len())
            + self
                .families
                .iter()
                .map(|family: &Family| family.branches.len())
                .sum::<usize>()
    }
}
