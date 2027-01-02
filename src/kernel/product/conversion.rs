use super::{CONVERSION, Checked, Checker, Edit, Id, Node};
use crate::CheckError::Unsupported;
use crate::natural::{Magnitude, Natural};
use crate::term::{ConstructorInfo, InductiveInfo, NameId};

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

fn peel_successor(
    value: Magnitude,
    large: impl FnOnce(u32) -> Checked<Magnitude>,
) -> Checked<Option<Magnitude>> {
    match value {
        Magnitude::Small(n) => Ok(n.checked_sub(1).map(Magnitude::Small)),
        Magnitude::Interned(id) => large(id).map(Some),
    }
}

fn successor_view(
    nat: Option<&crate::export::CheckedNat>,
    owner: NameId,
    literal: Natural,
    large: impl FnOnce(u32) -> Checked<Magnitude>,
) -> Checked<(NameId, Node)> {
    let [family, zero, succ] = nat.ok_or(CONVERSION)?.constants();
    if owner != family || literal.family != family {
        return Err(CONVERSION);
    }
    let field = match peel_successor(literal.value, large)?.ok_or(CONVERSION)? {
        Magnitude::Small(0) => Node::Const(zero, 0),
        value => Node::Nat(Natural { family, value }),
    };
    Ok((succ, field))
}

fn eta_constructor(info: &InductiveInfo) -> Option<&ConstructorInfo> {
    eta_candidate(
        info.has_eta,
        info.has_projections,
        info.num_indices,
        &info.constructors,
    )
}

fn eta_candidate(
    eta: bool,
    projections: bool,
    indices: usize,
    constructors: &[ConstructorInfo],
) -> Option<&ConstructorInfo> {
    match constructors {
        [ctor] if eta && projections && indices == 0 => Some(ctor),
        _ => None,
    }
}

fn fields(arguments: &[Id], params: usize, count: usize) -> Option<&[Id]> {
    arguments
        .get(params..)
        .filter(|values| values.len() == count)
}

pub(super) fn major_position(
    params: usize,
    motives: usize,
    minors: usize,
    indices: usize,
) -> Option<usize> {
    params
        .checked_add(motives)?
        .checked_add(minors)?
        .checked_add(indices)
}

fn binding_redex(head: Node, args: &[Id]) -> Option<(Id, Id, usize)> {
    match head {
        Node::Lam(_, body) => Some((body, *args.first()?, 1)),
        Node::Let(_, value, body) => Some((body, value, 0)),
        _ => None,
    }
}

#[derive(Debug, Eq, PartialEq)]
enum CommonType {
    Different,
    Proof,
    Data,
}

fn classify(
    left_prop: bool,
    right_prop: bool,
    convertible: impl FnOnce() -> Checked<bool>,
) -> Checked<CommonType> {
    if left_prop != right_prop || !convertible()? {
        Ok(CommonType::Different)
    } else if left_prop {
        Ok(CommonType::Proof)
    } else {
        Ok(CommonType::Data)
    }
}

impl Checker<'_> {
    fn large_predecessor(&mut self, id: u32) -> Checked<Magnitude> {
        let store = &mut self.store;
        store
            .arena
            .naturals
            .predecessor(&mut store.predecessors, id, |len| {
                store.remaining = store.remaining.checked_sub(len).ok_or(super::LIMIT)?;
                Ok(())
            })
    }

    fn lift(&mut self, term: Id, shift: usize) -> Checked<Id> {
        self.store.rewrite(term, Edit::Lift(shift))
    }

    fn instantiate(&mut self, body: Id, value: Id) -> Checked<Id> {
        self.store.substitute(body, &[value])
    }

    pub(super) fn spine(&mut self, mut term: Id) -> Checked<(Id, Vec<Id>)> {
        let mut arguments = Vec::new();
        while let Node::App(function, argument) = self.store.nodes[term] {
            self.store.visit()?;
            arguments.push(argument);
            term = function;
        }
        arguments.reverse();
        Ok((term, arguments))
    }

    fn apply_all(&mut self, mut function: Id, arguments: &[Id]) -> Checked<Id> {
        for &argument in arguments {
            self.store.visit()?;
            function = self.store.intern(Node::App(function, argument));
        }
        Ok(function)
    }

    fn project(
        &mut self,
        owner: NameId,
        index: usize,
        receiver: Id,
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let info = self
            .lookup(owner)?
            .inductive
            .as_deref()
            .ok_or(Unsupported("missing projection evidence"))?;
        let [ctor] = &*info.constructors else {
            return Err(Unsupported("not a structure"));
        };
        if info.family != owner
            || !info.has_projections
            || info.num_indices != 0
            || index >= ctor.num_fields
        {
            return Err(Unsupported("unchecked projection"));
        }
        let receiver = self.whnf(receiver, fuel)?;
        if let Node::Literal(value) = self.store.nodes[receiver] {
            let bytes = value.project(self.store.arena.strings.as_ref(), owner, index)?;
            return Ok(Some(self.store.intern(Node::Literal(bytes))));
        }
        let (head, args) = self.spine(receiver)?;
        if !matches!(self.store.nodes[head], Node::Const(name, _) if name == ctor.name) {
            return Ok(None);
        }
        let values = fields(&args, info.num_params, ctor.num_fields)
            .ok_or(Unsupported("projection constructor arguments"))?;
        Ok(Some(values[index]))
    }

    fn expand_major(
        &mut self,
        info: &InductiveInfo,
        argument: Id,
        params: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let [ctor] = &*info.constructors else {
            return Err(Unsupported("missing unique constructor"));
        };
        if info.k && ctor.num_fields != 0 {
            return Err(Unsupported("expected fieldless constructor"));
        }
        let expected = self.inferred_head(argument, fuel)?;
        let (head, _) = self.spine(expected)?;
        let Node::Const(owner, levels) = self.store.nodes[head] else {
            return Ok(None);
        };
        if owner != info.family || (info.k && !self.proposition(expected, fuel)?) {
            return Ok(None);
        }
        let constructor = self.store.intern(Node::Const(ctor.name, levels));
        let mut value = self.apply_all(constructor, params)?;
        for index in 0..ctor.num_fields {
            self.store.visit()?;
            let projection = self.store.intern(Node::Proj(info.family, index, argument));
            value = self.store.intern(Node::App(value, projection));
        }
        let actual = self.infer(value, fuel)?.1;
        Ok(self.defeq(actual, expected, fuel)?.then_some(value))
    }

    fn iota(
        &mut self,
        name: NameId,
        levels: usize,
        args: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let decl = self.lookup(name)?;
        let Some(info) = decl.recursor_info() else {
            return Ok(None);
        };
        let major = major_position(
            info.num_params,
            info.num_motives,
            info.num_minors,
            info.num_indices,
        )
        .ok_or(Unsupported("recursor arity"))?;
        let Some(&argument) = args.get(major) else {
            return Ok(None);
        };
        let value = if info.k {
            argument
        } else {
            self.whnf(argument, fuel)?
        };
        let (mut head, mut actuals) = if let Node::Nat(literal) = self.store.nodes[value] {
            self.store.visit()?;
            let (succ, field) =
                successor_view(self.store.arena.nat.as_ref(), info.family, literal, |id| {
                    self.large_predecessor(id)
                })?;
            (
                self.store.intern(Node::Const(succ, 0)),
                vec![self.store.intern(field)],
            )
        } else {
            self.spine(value)?
        };
        let needs_eta = eta_constructor(info).is_some_and(
            |ctor| !matches!(self.store.nodes[head], Node::Const(name, _) if name == ctor.name),
        );
        if info.k || needs_eta {
            let Some(expanded) = self.expand_major(info, value, &args[..info.num_params], fuel)?
            else {
                return Ok(None);
            };
            (head, actuals) = self.spine(expanded)?;
        }
        let Node::Const(constructor, instance) = self.store.nodes[head] else {
            return Ok(None);
        };
        let Some(rule) = info
            .constructors
            .iter()
            .find(|ctor| ctor.name == constructor)
        else {
            return Ok(None);
        };
        let rhs = rule.rhs.ok_or(Unsupported("missing computation rule"))?;
        let values = fields(&actuals, info.num_params, rule.num_fields)
            .ok_or(Unsupported("recursor constructor arguments"))?;
        if !self.store.levels[levels].ends_with(&self.store.levels[instance]) {
            return Err(Unsupported("recursor constructor universes"));
        }
        for index in 0..info.num_params {
            if !self.defeq(args[index], actuals[index], fuel)? {
                return Err(Unsupported("recursor constructor parameters"));
            }
        }
        let rule = self.instance(rhs, decl, levels)?;
        let applied = self.apply_all(rule, &args[..major - info.num_indices])?;
        let result = self.apply_all(applied, values)?;
        self.apply_all(result, &args[major + 1..]).map(Some)
    }

    pub(super) fn whnf(&mut self, mut term: Id, mut fuel: usize) -> Checked<Id> {
        loop {
            fuel = self.store.step(fuel)?;
            let (head, args) = self.spine(term)?;
            if let Some((body, value, consumed)) = binding_redex(self.store.nodes[head], &args) {
                let result = self.instantiate(body, value)?;
                term = self.apply_all(result, &args[consumed..])?;
                continue;
            }
            let next = match self.store.nodes[head] {
                Node::Alias(name, instance) => {
                    let sort = self.store.alias_sort(&mut self.scope, name, instance)?;
                    self.store.intern(Node::Sort(sort))
                }
                Node::Definition(name, levels) => {
                    let decl = self.store.declarations.get(&name).ok_or(CONVERSION)?;
                    let body = decl.body.ok_or(CONVERSION)?;
                    if let Some(result) = self.native(name, levels, &args, fuel)? {
                        term = result;
                        continue;
                    }
                    self.instance(body, decl, levels)?
                }
                Node::Const(name, levels) if !args.is_empty() => {
                    let Some(result) = self.iota(name, levels, &args, fuel)? else {
                        return Ok(term);
                    };
                    term = result;
                    continue;
                }
                Node::Proj(owner, index, receiver) => {
                    let Some(field) = self.project(owner, index, receiver, fuel)? else {
                        return Ok(term);
                    };
                    field
                }
                _ => return Ok(term),
            };
            term = self.apply_all(next, &args)?;
        }
    }

    fn inferred_head(&mut self, term: Id, fuel: usize) -> Checked<Id> {
        let ty = self.infer(term, fuel)?.1;
        self.whnf(ty, fuel)
    }

    fn under_binder(&mut self, domain: Id, left: Id, right: Id, fuel: usize) -> Checked<bool> {
        self.context.push(domain);
        let result = self.defeq(left, right, fuel);
        self.context.pop();
        result
    }

    fn function_eta(&mut self, domain: Id, body: Id, other: Id, fuel: usize) -> Checked<bool> {
        let function = self.lift(other, 1)?;
        let fresh = self.store.intern(Node::Var(0));
        let expanded = self.store.intern(Node::App(function, fresh));
        self.under_binder(domain, body, expanded, fuel)
    }

    fn structure_eta(
        &mut self,
        info: &InductiveInfo,
        left: Id,
        right: Id,
        fuel: usize,
    ) -> Checked<bool> {
        let Some(ctor) = eta_constructor(info) else {
            return Ok(false);
        };
        for (candidate, receiver) in [(left, right), (right, left)] {
            let (head, args) = self.spine(candidate)?;
            if !matches!(self.store.nodes[head], Node::Const(name, _) if name == ctor.name) {
                continue;
            }
            let values = fields(&args, info.num_params, ctor.num_fields)
                .ok_or(Unsupported("eta constructor arguments"))?;
            for (index, &value) in values.iter().enumerate() {
                let projection = self.store.intern(Node::Proj(info.family, index, receiver));
                if !self.defeq(value, projection, fuel)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    fn proposition(&mut self, ty: Id, fuel: usize) -> Checked<bool> {
        let sort = self.inferred_head(ty, fuel)?;
        Ok(self.store.nodes[sort] == Node::Sort(0))
    }

    fn unique(&mut self, ty: Id, fuel: usize) -> Checked<bool> {
        let fuel = self.store.step(fuel)?;
        if self.proposition(ty, fuel)? {
            return Ok(true);
        }
        let ty = self.whnf(ty, fuel)?;
        if let Node::Pi(domain, body) = self.store.nodes[ty] {
            self.context.push(domain);
            let result = self.unique(body, fuel);
            self.context.pop();
            return result;
        }
        let (head, params) = self.spine(ty)?;
        let Node::Const(name, levels) = self.store.nodes[head] else {
            return Ok(false);
        };
        let Some(info) = self.lookup(name)?.inductive.as_deref() else {
            return Ok(false);
        };
        let Some(ctor) = eta_constructor(info) else {
            return Ok(false);
        };
        if info.family != name || info.num_params != params.len() {
            return Ok(false);
        }
        let decl = self.lookup(ctor.name)?;
        let mut telescope = self.instance(decl.ty, decl, levels)?;
        for param in params {
            let Node::Pi(_, body) = self.store.nodes[telescope] else {
                return Err(Unsupported("eta parameter"));
            };
            telescope = self.instantiate(body, param)?;
        }
        let depth = self.context.len();
        let result = (|| {
            for _ in 0..ctor.num_fields {
                let Node::Pi(domain, body) = self.store.nodes[telescope] else {
                    return Err(Unsupported("eta field"));
                };
                if !self.unique(domain, fuel)? {
                    return Ok(false);
                }
                self.context.push(domain);
                telescope = body;
            }
            Ok(true)
        })();
        self.context.truncate(depth);
        result
    }

    fn partial_eta(&mut self, term: Id, other: Id, mut ty: Id, mut fuel: usize) -> Checked<bool> {
        let (head, args) = self.spine(term)?;
        let Node::Const(name, _) = self.store.nodes[head] else {
            return Ok(false);
        };
        let (remaining, constructor) = if let Some(info) = self.lookup(name)?.inductive.as_deref() {
            if name == info.family || !info.k && eta_constructor(info).is_none() {
                return Ok(false);
            }
            let arity = major_position(
                info.num_params,
                info.num_motives,
                info.num_minors,
                info.num_indices,
            )
            .and_then(|major| major.checked_add(1))
            .ok_or(Unsupported("recursor arity"))?;
            if args.len() >= arity {
                return Ok(false);
            }
            (arity - args.len(), None)
        } else {
            let mut result = ty;
            let mut remaining = 0;
            while let Node::Pi(_, body) = self.store.nodes[result] {
                self.store.visit()?;
                result = body;
                remaining += 1;
            }
            let (head, _) = self.spine(result)?;
            let Node::Const(owner, _) = self.store.nodes[head] else {
                return Ok(false);
            };
            let Some(info) = self.lookup(owner)?.inductive.as_deref() else {
                return Ok(false);
            };
            if info.family != owner || eta_constructor(info).is_none_or(|ctor| ctor.name != name) {
                return Ok(false);
            }
            (remaining, Some(info))
        };
        let depth = self.context.len();
        let result = (|| {
            let mut left = term;
            let mut right = other;
            let fresh = self.store.intern(Node::Var(0));
            for _ in 0..remaining {
                fuel = self.store.step(fuel)?;
                let pi = self.whnf(ty, fuel)?;
                let Node::Pi(domain, body) = self.store.nodes[pi] else {
                    return Ok(false);
                };
                let function = self.lift(left, 1)?;
                left = self.store.intern(Node::App(function, fresh));
                let function = self.lift(right, 1)?;
                right = self.store.intern(Node::App(function, fresh));
                self.context.push(domain);
                ty = body;
            }
            if let Some(info) = constructor {
                return self.structure_eta(info, left, right, fuel);
            }
            let reduced = self.whnf(left, fuel)?;
            Ok(reduced != left && self.defeq(reduced, right, fuel)?)
        })();
        self.context.truncate(depth);
        result
    }

    fn typed_equality(&mut self, left: Id, right: Id, fuel: usize) -> Checked<bool> {
        let lhs = self.inferred_head(left, fuel)?;
        let rhs = self.inferred_head(right, fuel)?;
        if matches!(self.store.nodes[lhs], Node::Sort(_))
            || matches!(self.store.nodes[rhs], Node::Sort(_))
        {
            return Ok(false);
        }
        match classify(
            self.proposition(lhs, fuel)?,
            self.proposition(rhs, fuel)?,
            || self.defeq(lhs, rhs, fuel),
        )? {
            CommonType::Different => return Ok(false),
            CommonType::Proof => return Ok(true),
            CommonType::Data => {}
        }
        if let Node::Pi(domain, _) = self.store.nodes[lhs] {
            match (self.store.nodes[left], self.store.nodes[right]) {
                (Node::Lam(_, body), _) => return self.function_eta(domain, body, right, fuel),
                (_, Node::Lam(_, body)) => return self.function_eta(domain, body, left, fuel),
                _ => {}
            }
            if self.partial_eta(left, right, lhs, fuel)?
                || self.partial_eta(right, left, lhs, fuel)?
            {
                return Ok(true);
            }
        }
        let (head, _) = self.spine(lhs)?;
        if let Node::Const(name, _) = self.store.nodes[head]
            && let Some(info) = self.lookup(name)?.inductive.as_deref()
            && info.family == name
            && self.structure_eta(info, left, right, fuel)?
        {
            return Ok(true);
        }
        self.unique(lhs, fuel)
    }

    pub(super) fn defeq(&mut self, left: Id, right: Id, fuel: usize) -> Checked<bool> {
        let fuel = self.store.step(fuel)?;
        let depth = self.context.len();
        let result = self.compare_heads(left, right, fuel);
        self.context.truncate(depth);
        result
    }

    // Traverse only successors already present in the other term. A literal
    // with a million digits must never allocate a million constructor nodes.
    fn literal_eq(&mut self, literal: Natural, mut other: Id, fuel: usize) -> Checked<bool> {
        let [family, zero, succ] = self.store.arena.nat.as_ref().ok_or(CONVERSION)?.constants();
        if family != literal.family {
            return Err(CONVERSION);
        }
        let mut remaining = literal.value;
        loop {
            self.store.visit()?;
            match self.store.nodes[other] {
                Node::Nat(n) => return Ok(n.family == family && remaining == n.value),
                Node::Const(name, levels) => {
                    return Ok(name == zero
                        && self.store.levels[levels].is_empty()
                        && remaining == Magnitude::Small(0));
                }
                Node::App(function, argument) => {
                    let head = self.reduce(function, fuel)?;
                    if !matches!(self.store.nodes[head], Node::Const(name, levels)
                        if name == succ && self.store.levels[levels].is_empty())
                    {
                        return Err(CONVERSION);
                    }
                    let Some(previous) =
                        peel_successor(remaining, |id| self.large_predecessor(id))?
                    else {
                        return Ok(false);
                    };
                    remaining = previous;
                    other = self.reduce(argument, fuel)?;
                }
                _ => return Err(CONVERSION),
            }
        }
    }

    fn compare_heads(&mut self, mut left: Id, mut right: Id, fuel: usize) -> Checked<bool> {
        loop {
            if left == right {
                return Ok(true);
            }
            left = self.reduce(left, fuel)?;
            right = self.reduce(right, fuel)?;
            if left == right {
                return Ok(true);
            }
            match (self.store.nodes[left], self.store.nodes[right]) {
                (Node::Pi(domain, body), Node::Pi(other, result))
                | (Node::Lam(domain, body), Node::Lam(other, result)) => {
                    if domain != other && !self.defeq(domain, other, fuel)? {
                        return Ok(false);
                    }
                    self.context.push(domain);
                    left = body;
                    right = result;
                    self.store.visit()?;
                }
                _ => break,
            }
        }
        match (self.store.nodes[left], self.store.nodes[right]) {
            (Node::Literal(first), Node::Literal(second)) => return Ok(first == second),
            (Node::Literal(_), _) | (_, Node::Literal(_)) => {
                return Err(Unsupported("string or byte array conversion"));
            }
            (Node::Nat(value), _) => return self.literal_eq(value, right, fuel),
            (_, Node::Nat(value)) => return self.literal_eq(value, left, fuel),
            (Node::Pi(..) | Node::Sort(_), _) | (_, Node::Pi(..) | Node::Sort(_)) => {
                return Ok(false);
            }
            (Node::Const(name, levels), Node::Const(other, instance))
                if name == other && self.store.levels[levels] == self.store.levels[instance] =>
            {
                return Ok(true);
            }
            (Node::App(..), Node::App(..)) if self.same_application(left, right, fuel)? => {
                return Ok(true);
            }
            (Node::Proj(owner, field, subject), Node::Proj(name, index, receiver))
                if owner == name && field == index && self.defeq(subject, receiver, fuel)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        self.typed_equality(left, right, fuel)
    }

    fn same_application(&mut self, mut left: Id, mut right: Id, fuel: usize) -> Checked<bool> {
        let mut arguments = Vec::new();
        while left != right
            && let (Node::App(function, arg), Node::App(other, value)) =
                (self.store.nodes[left], self.store.nodes[right])
        {
            self.store.visit()?;
            arguments.push((arg, value));
            left = function;
            right = other;
        }
        if left != right && !self.defeq(left, right, fuel)? {
            return Ok(false);
        }
        for (arg, value) in arguments.into_iter().rev() {
            if arg != value && !self.defeq(arg, value, fuel)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
