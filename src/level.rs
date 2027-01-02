mod atom;
#[cfg(test)]
mod delta;
mod substitution;
#[cfg(test)]
mod tests;

use crate::CheckError::{self, Invalid, Malformed, Unsupported};
use crate::term::NameId;
use atom::Atom;
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LevelId(u32);

impl LevelId {
    pub const ZERO: Self = Self(0);
}

#[derive(Clone, Copy)]
pub enum Level {
    Param(NameId),
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
}

#[derive(Default)]
pub struct Levels(Vec<Level>);

impl Levels {
    pub fn get(&self, id: LevelId) -> Option<Level> {
        self.0.get((id.0 as usize).checked_sub(1)?).copied()
    }

    pub fn resolve(&self, index: u32) -> Result<LevelId, CheckError> {
        if index as usize > self.0.len() {
            return Err(Malformed("unknown level"));
        }
        Ok(LevelId(index))
    }

    pub fn push(&mut self, index: u32, level: Level) -> Result<LevelId, CheckError> {
        if index == 0 || index as usize - 1 != self.0.len() {
            return Err(Malformed("nonconsecutive level index"));
        }
        if matches!(level, Level::Param(NameId(0))) {
            return Err(Malformed("anonymous universe parameter"));
        }
        self.0.push(level);
        Ok(LevelId(index))
    }
}

#[derive(Clone, Default, Eq, Hash, PartialEq)]
struct Normal(Vec<Atom>);

const LIMIT: CheckError = Unsupported("universe normalization limit");

fn product<Universe: Clone>(
    forms: &[&Universe],
    domains: &[usize],
    body: usize,
    mut imax: impl FnMut(&Universe, &Universe) -> Result<Universe, CheckError>,
) -> Result<Universe, CheckError> {
    let mut result = forms[body].clone();
    for &domain in domains.iter().rev() {
        result = imax(forms[domain], &result)?;
    }
    Ok(result)
}

impl Normal {
    fn singleton_leq(lower: &[Atom], upper: &[Atom]) -> Option<bool> {
        match (lower, upper) {
            ([], _) => Some(true),
            (_, []) => Some(false),
            ([left], [right]) => Some(right.dominates(*left)),
            _ => None,
        }
    }

    fn insert(&mut self, atom: Atom, budget: &mut usize) -> Result<Atom, CheckError> {
        *budget = budget.checked_sub(self.0.len() + 1).ok_or(LIMIT)?;
        if let Some(cover) = self.0.iter().find(|old| old.dominates(atom)) {
            return Ok(*cover);
        }
        self.0.retain(|old| !atom.dominates(*old));
        self.0.push(atom);
        Ok(atom)
    }

    fn successor(&self, budget: &mut usize) -> Result<Self, CheckError> {
        let mut result = Self::default();
        result.insert(Atom::ONE, budget)?;
        for atom in &self.0 {
            result.insert(atom.successor().ok_or(LIMIT)?, budget)?;
        }
        result.0.sort_unstable();
        Ok(result)
    }

    fn join(&self, rhs: &Self, imax: bool, budget: &mut usize) -> Result<Self, CheckError> {
        if imax && rhs.0.is_empty() {
            return Ok(Self::default());
        }
        let mut result = rhs.clone();
        for left in &self.0 {
            if imax {
                for right in &rhs.0 {
                    let cover = result.insert(left.when_positive(*right), budget)?;
                    if cover.dominates(*left) {
                        break;
                    }
                }
            } else {
                result.insert(*left, budget)?;
            }
        }
        result.0.sort_unstable();
        Ok(result)
    }
}

pub struct Scope<'a> {
    levels: &'a Levels,
    substitution: HashMap<NameId, Normal>,
    memo: HashMap<LevelId, Option<Normal>>,
    parameter_names: HashMap<LevelId, HashSet<NameId>>,
    sorts: HashMap<Normal, usize>,
    forms: Vec<Normal>,
    budget: usize,
}

pub(crate) struct Bindings {
    substitution: HashMap<NameId, Normal>,
    memo: HashMap<LevelId, Option<Normal>>,
}

impl<'a> Scope<'a> {
    pub fn new(levels: &'a Levels, params: &[NameId]) -> Result<Self, CheckError> {
        if params.len() > Atom::PARAMETERS {
            return Err(Unsupported("too many universe parameters"));
        }
        let arguments = (0..params.len()).map(|slot| Normal(vec![Atom::parameter(slot)]));
        Ok(Self {
            levels,
            substitution: Self::bind(params, arguments.map(Ok))?,
            memo: HashMap::new(),
            parameter_names: HashMap::new(),
            sorts: HashMap::new(),
            forms: Vec::new(),
            budget: 4_000_000,
        })
    }

    fn bind(
        params: &[NameId],
        arguments: impl ExactSizeIterator<Item = Result<Normal, CheckError>>,
    ) -> Result<HashMap<NameId, Normal>, CheckError> {
        let bindings =
            substitution::bindings(params, arguments).ok_or(Invalid("universe arity mismatch"))?;
        let mut substitution = HashMap::new();
        for (name, argument) in bindings {
            if name == NameId(0) || substitution.insert(name, argument?).is_some() {
                return Err(Malformed("invalid universe parameter list"));
            }
        }
        Ok(substitution)
    }

    pub(crate) fn charge_arguments(&mut self, levels: &[LevelId]) -> Result<(), CheckError> {
        self.budget = self.budget.checked_sub(levels.len()).ok_or(LIMIT)?;
        Ok(())
    }

    pub(crate) fn parameter_slots(
        &mut self,
        root: LevelId,
        params: &[NameId],
    ) -> Result<Vec<usize>, CheckError> {
        if let Some(used) = self.parameter_names.get(&root) {
            return Ok(Self::slots(params, used));
        }
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        let mut used = HashSet::new();
        while let Some(level) = pending.pop() {
            if level == LevelId::ZERO || !seen.insert(level) {
                continue;
            }
            self.budget = self.budget.checked_sub(1).ok_or(LIMIT)?;
            match self.levels.get(level).ok_or(Malformed("unknown level"))? {
                Level::Param(name) => {
                    used.insert(name);
                }
                Level::Succ(child) => pending.push(child),
                Level::Max(left, right) | Level::IMax(left, right) => pending.extend([left, right]),
            }
        }
        let slots = Self::slots(params, &used);
        self.parameter_names.insert(root, used);
        Ok(slots)
    }

    pub(crate) fn visited_parameter_slots(&self, params: &[NameId]) -> Vec<usize> {
        let used = self
            .memo
            .keys()
            .filter_map(|&id| match self.levels.get(id) {
                Some(Level::Param(name)) => Some(name),
                _ => None,
            })
            .collect();
        Self::slots(params, &used)
    }

    fn slots(params: &[NameId], used: &HashSet<NameId>) -> Vec<usize> {
        params
            .iter()
            .enumerate()
            .filter_map(|(slot, name)| used.contains(name).then_some(slot))
            .collect()
    }

    pub fn with_arguments<T>(
        &mut self,
        params: &[NameId],
        levels: &[LevelId],
        check: impl FnOnce(&mut Self) -> Result<T, CheckError>,
    ) -> Result<T, CheckError> {
        let arguments = levels.iter().map(|&level| {
            self.normalize(level)?;
            self.memo[&level].clone().ok_or(LIMIT)
        });
        let substitution = Self::bind(params, arguments)?;
        self.with_substitution(substitution, check)
    }

    pub(crate) fn instantiate_sort(
        &mut self,
        params: &[NameId],
        arguments: &[usize],
        level: LevelId,
    ) -> Result<usize, CheckError> {
        let forms = arguments.iter().map(|&id| {
            if id == 0 {
                Ok(Normal::default())
            } else {
                self.forms.get(id - 1).cloned().ok_or(LIMIT)
            }
        });
        let substitution = Self::bind(params, forms)?;
        self.with_substitution(substitution, |scope| scope.sort(level))
    }

    fn with_substitution<T>(
        &mut self,
        substitution: HashMap<NameId, Normal>,
        check: impl FnOnce(&mut Self) -> Result<T, CheckError>,
    ) -> Result<T, CheckError> {
        let caller = self.enter(substitution);
        let result = check(self);
        self.restore(caller);
        result
    }

    fn enter(&mut self, substitution: HashMap<NameId, Normal>) -> Bindings {
        Bindings {
            substitution: std::mem::replace(&mut self.substitution, substitution),
            memo: std::mem::take(&mut self.memo),
        }
    }

    pub(crate) fn enter_sorts(
        &mut self,
        params: &[NameId],
        sorts: &[usize],
    ) -> Result<Bindings, CheckError> {
        let zero = Normal::default();
        let arguments = sorts.iter().map(|&sort| {
            let normal = if sort == 0 {
                &zero
            } else {
                &self.forms[sort - 1]
            };
            self.budget = self.budget.checked_sub(normal.0.len() + 1).ok_or(LIMIT)?;
            Ok(normal.clone())
        });
        let substitution = Self::bind(params, arguments)?;
        Ok(self.enter(substitution))
    }

    pub(crate) fn restore(&mut self, caller: Bindings) {
        self.memo = caller.memo;
        self.substitution = caller.substitution;
    }

    fn check_discarded(&mut self, root: LevelId) -> Result<(), CheckError> {
        let mut pending = vec![(root, false)];
        while let Some((id, checked)) = pending.pop() {
            if id == LevelId::ZERO || self.memo.contains_key(&id) {
                continue;
            }
            if checked {
                self.memo.insert(id, None);
                continue;
            }
            self.budget = self.budget.checked_sub(1).ok_or(LIMIT)?;
            pending.push((id, true));
            match self.levels.get(id).ok_or(Malformed("unknown level"))? {
                Level::Param(name) => {
                    if !self.substitution.contains_key(&name) {
                        return Err(Invalid("unbound universe parameter"));
                    }
                }
                Level::Succ(child) => pending.push((child, false)),
                Level::Max(left, right) | Level::IMax(left, right) => {
                    pending.extend([(left, false), (right, false)]);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn normalize(&mut self, root: LevelId) -> Result<(), CheckError> {
        let mut pending = vec![root];
        while let Some(&id) = pending.last() {
            let cached = self.memo.get(&id);
            if let Some(Some(_)) = cached {
                pending.pop();
                continue;
            }
            let visit = usize::from(cached.is_none());
            let result = if id == LevelId::ZERO {
                Normal::default()
            } else {
                let node = self.levels.0[id.0 as usize - 1];
                match node {
                    Level::Param(name) => self
                        .substitution
                        .get(&name)
                        .ok_or(Invalid("unbound universe parameter"))?
                        .clone(),
                    Level::Succ(child) => {
                        let Some(Some(value)) = self.memo.get(&child) else {
                            pending.push(child);
                            continue;
                        };
                        value.successor(&mut self.budget)?
                    }
                    Level::Max(left, right) | Level::IMax(left, right) => {
                        let Some(Some(rhs)) = self.memo.get(&right) else {
                            pending.push(right);
                            continue;
                        };
                        let imax = matches!(node, Level::IMax(..));
                        if imax && rhs.0.is_empty() {
                            self.check_discarded(left)?;
                            Normal::default()
                        } else {
                            let Some(Some(lhs)) = self.memo.get(&left) else {
                                pending.push(left);
                                continue;
                            };
                            lhs.join(rhs, imax, &mut self.budget)?
                        }
                    }
                }
            };
            self.budget = self
                .budget
                .checked_sub(result.0.len() + visit)
                .ok_or(LIMIT)?;
            self.memo.insert(id, Some(result));
            pending.pop();
        }
        Ok(())
    }

    pub fn sort(&mut self, id: LevelId) -> Result<usize, CheckError> {
        if id == LevelId::ZERO {
            return Ok(0);
        }
        self.normalize(id)?;
        Ok(self.intern(self.memo[&id].clone().ok_or(LIMIT)?))
    }

    pub fn parameter_sort(&mut self, name: NameId) -> Result<usize, CheckError> {
        let normal = self
            .substitution
            .get(&name)
            .ok_or(Invalid("unbound universe parameter"))?;
        Ok(self.intern(normal.clone()))
    }

    pub fn sort_type(&mut self, id: LevelId) -> Result<usize, CheckError> {
        self.normalize(id)?;
        let successor = self.memo[&id]
            .as_ref()
            .ok_or(LIMIT)?
            .successor(&mut self.budget)?;
        Ok(self.intern(successor))
    }

    pub(crate) fn leq(&mut self, lower: usize, upper: usize) -> Result<bool, CheckError> {
        if lower == 0 || lower == upper {
            return Ok(true);
        }
        if upper == 0 {
            return Ok(false);
        }
        let lower = self.forms.get(lower - 1).ok_or(LIMIT)?;
        let upper = self.forms.get(upper - 1).ok_or(LIMIT)?;
        if let Some(result) = Normal::singleton_leq(&lower.0, &upper.0) {
            return Ok(result);
        }
        Ok(&lower.join(upper, false, &mut self.budget)? == upper)
    }

    pub fn product_sort(&mut self, domains: &[usize], body: usize) -> Result<usize, CheckError> {
        let zero = Normal::default();
        let forms: Vec<_> = std::iter::once(&zero).chain(&self.forms).collect();
        let result = product(&forms, domains, body, |domain, result| {
            domain.join(result, true, &mut self.budget)
        })?;
        Ok(self.intern(result))
    }

    pub(crate) fn successor(&mut self, sort: usize) -> Result<usize, CheckError> {
        let zero = Normal::default();
        let normal = if sort == 0 {
            &zero
        } else {
            &self.forms[sort - 1]
        };
        let successor = normal.successor(&mut self.budget)?;
        Ok(self.intern(successor))
    }

    fn intern(&mut self, normal: Normal) -> usize {
        if normal.0.is_empty() {
            return 0;
        }
        *self.sorts.entry(normal).or_insert_with_key(|key| {
            self.forms.push(key.clone());
            self.forms.len()
        })
    }
}

#[cfg(kani)]
pub(crate) fn bounded_leq(lower: usize, upper: usize) -> Result<bool, CheckError> {
    let forms: [&[Atom]; 3] = [&[], &[Atom::ONE], &[Atom::ONE.successor().unwrap()]];
    Normal::singleton_leq(forms[lower], forms[upper]).ok_or(LIMIT)
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn product_universes() {
    let levels: [u32; 3] = kani::any();
    let forms = [&levels[0], &levels[1], &levels[2]];
    let domains: [usize; 4] = kani::any();
    let count: usize = kani::any();
    let body: usize = kani::any();
    kani::assume(count <= domains.len() && body < levels.len());
    let mut maximum = levels[body];
    for &domain in &domains[..count] {
        kani::assume(domain < levels.len());
        maximum = maximum.max(levels[domain]);
    }
    let result = product(&forms, &domains[..count], body, |&left, &right| {
        Ok(if right == 0 { 0 } else { left.max(right) })
    })
    .unwrap();
    assert_eq!(result, if levels[body] == 0 { 0 } else { maximum });
    kani::cover!(count == 4 && maximum > 0 && result == 0);
    kani::cover!(count == 4 && result > levels[body]);
}
