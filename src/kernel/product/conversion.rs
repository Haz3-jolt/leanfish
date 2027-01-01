use super::{Checked, Checker, Id, Node};
use crate::CheckError::Unsupported;
use crate::term::{ConstructorInfo, InductiveInfo, NameId};

#[cfg(kani)]
mod proofs;
#[cfg(test)]
mod tests;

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

fn major_position(params: usize, motives: usize, minors: usize, indices: usize) -> Option<usize> {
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
    pub(super) fn spine(&mut self, mut term: Id) -> Checked<(Id, Vec<Id>)> {
        let mut arguments = Vec::new();
        while let Node::App(function, argument) = self.nodes[term] {
            self.step(1)?;
            arguments.push(argument);
            term = function;
        }
        arguments.reverse();
        Ok((term, arguments))
    }

    fn apply_all(&mut self, mut function: Id, arguments: &[Id]) -> Checked<Id> {
        for &argument in arguments {
            self.step(1)?;
            function = self.intern(Node::App(function, argument));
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
        let (head, args) = self.spine(receiver)?;
        if !matches!(self.nodes[head], Node::Const(name, _) if name == ctor.name) {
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
        let Node::Const(owner, levels) = self.nodes[head] else {
            return Ok(None);
        };
        if owner != info.family || (info.k && !self.proposition(expected, fuel)?) {
            return Ok(None);
        }
        let constructor = self.intern(Node::Const(ctor.name, levels));
        let mut value = self.apply_all(constructor, params)?;
        for index in 0..ctor.num_fields {
            self.step(1)?;
            let projection = self.intern(Node::Proj(info.family, index, argument));
            value = self.intern(Node::App(value, projection));
        }
        let actual = self.infer(value, fuel)?;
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
        let Some(info) = decl.inductive.as_deref().filter(|info| info.family != name) else {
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
        let (mut head, mut actuals) = self.spine(value)?;
        let needs_eta = eta_constructor(info).is_some_and(
            |ctor| !matches!(self.nodes[head], Node::Const(name, _) if name == ctor.name),
        );
        if info.k || needs_eta {
            let Some(expanded) = self.expand_major(info, value, &args[..info.num_params], fuel)?
            else {
                return Ok(None);
            };
            (head, actuals) = self.spine(expanded)?;
        }
        let Node::Const(constructor, instance) = self.nodes[head] else {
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
        if !self.levels[levels].ends_with(&self.levels[instance]) {
            return Err(Unsupported("recursor constructor universes"));
        }
        for index in 0..info.num_params {
            if !self.defeq(args[index], actuals[index], fuel)? {
                return Err(Unsupported("recursor constructor parameters"));
            }
        }
        let rule = self.instance(rhs, &decl.params, levels)?;
        let applied = self.apply_all(rule, &args[..major - info.num_indices])?;
        let result = self.apply_all(applied, values)?;
        self.apply_all(result, &args[major + 1..]).map(Some)
    }

    pub(super) fn whnf(&mut self, mut term: Id, mut fuel: usize) -> Checked<Id> {
        loop {
            fuel = self.step(fuel)?;
            let (head, args) = self.spine(term)?;
            if let Some((body, value, consumed)) = binding_redex(self.nodes[head], &args) {
                let result = self.instantiate(body, value)?;
                term = self.apply_all(result, &args[consumed..])?;
                continue;
            }
            let next = match self.nodes[head] {
                Node::Const(name, levels) => {
                    let decl = self.lookup(name)?;
                    if let Some(body) = decl.body {
                        self.instance(body, &decl.params, levels)?
                    } else if let Some(result) = self.iota(name, levels, &args, fuel)? {
                        term = result;
                        continue;
                    } else {
                        return Ok(term);
                    }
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
        let ty = self.infer(term, fuel)?;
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
        let fresh = self.intern(Node::Var(0));
        let expanded = self.intern(Node::App(function, fresh));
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
            if !matches!(self.nodes[head], Node::Const(name, _) if name == ctor.name) {
                continue;
            }
            let values = fields(&args, info.num_params, ctor.num_fields)
                .ok_or(Unsupported("eta constructor arguments"))?;
            for (index, &value) in values.iter().enumerate() {
                let projection = self.intern(Node::Proj(info.family, index, receiver));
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
        Ok(self.nodes[sort] == Node::Sort(0))
    }

    fn unique(&mut self, ty: Id, fuel: usize) -> Checked<bool> {
        let fuel = self.step(fuel)?;
        if self.proposition(ty, fuel)? {
            return Ok(true);
        }
        let ty = self.whnf(ty, fuel)?;
        if let Node::Pi(domain, body) = self.nodes[ty] {
            self.context.push(domain);
            let result = self.unique(body, fuel);
            self.context.pop();
            return result;
        }
        let (head, params) = self.spine(ty)?;
        let Node::Const(name, levels) = self.nodes[head] else {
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
        let mut telescope = self.instance(decl.ty, &decl.params, levels)?;
        for param in params {
            let Node::Pi(_, body) = self.nodes[telescope] else {
                return Err(Unsupported("eta parameter"));
            };
            telescope = self.instantiate(body, param)?;
        }
        let depth = self.context.len();
        let result = (|| {
            for _ in 0..ctor.num_fields {
                let Node::Pi(domain, body) = self.nodes[telescope] else {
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
        let Node::Const(name, _) = self.nodes[head] else {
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
            while let Node::Pi(_, body) = self.nodes[result] {
                self.step(1)?;
                result = body;
                remaining += 1;
            }
            let (head, _) = self.spine(result)?;
            let Node::Const(owner, _) = self.nodes[head] else {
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
            let fresh = self.intern(Node::Var(0));
            for _ in 0..remaining {
                fuel = self.step(fuel)?;
                let pi = self.whnf(ty, fuel)?;
                let Node::Pi(domain, body) = self.nodes[pi] else {
                    return Ok(false);
                };
                let function = self.lift(left, 1)?;
                left = self.intern(Node::App(function, fresh));
                let function = self.lift(right, 1)?;
                right = self.intern(Node::App(function, fresh));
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
        if matches!(self.nodes[lhs], Node::Sort(_)) || matches!(self.nodes[rhs], Node::Sort(_)) {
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
        if let Node::Pi(domain, _) = self.nodes[lhs] {
            match (self.nodes[left], self.nodes[right]) {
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
        if let Node::Const(name, _) = self.nodes[head]
            && let Some(info) = self.lookup(name)?.inductive.as_deref()
            && info.family == name
            && self.structure_eta(info, left, right, fuel)?
        {
            return Ok(true);
        }
        self.unique(lhs, fuel)
    }

    pub(super) fn defeq(&mut self, left: Id, right: Id, fuel: usize) -> Checked<bool> {
        let fuel = self.step(fuel)?;
        if left == right {
            return Ok(true);
        }
        let left = self.whnf(left, fuel)?;
        let right = self.whnf(right, fuel)?;
        if left == right {
            return Ok(true);
        }
        match (self.nodes[left], self.nodes[right]) {
            (Node::Pi(domain, body), Node::Pi(other, result))
            | (Node::Lam(domain, body), Node::Lam(other, result)) => {
                return Ok(self.defeq(domain, other, fuel)?
                    && self.under_binder(domain, body, result, fuel)?);
            }
            (Node::Pi(..) | Node::Sort(_), _) | (_, Node::Pi(..) | Node::Sort(_)) => {
                return Ok(false);
            }
            (Node::Const(name, levels), Node::Const(other, instance))
                if name == other && self.levels[levels] == self.levels[instance] =>
            {
                return Ok(true);
            }
            (Node::App(function, arg), Node::App(other, value))
                if self.defeq(function, other, fuel)? && self.defeq(arg, value, fuel)? =>
            {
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
}
