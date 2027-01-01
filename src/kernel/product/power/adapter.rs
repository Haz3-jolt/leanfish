use super::{Checked, Checker, Id, LIMIT, NameId, Node, power};

#[derive(Default)]
pub(crate) struct PowerNames {
    pub(super) power: Option<NameId>,
    pub(super) mul: Option<NameId>,
    pub(super) add: Option<NameId>,
}

impl PowerNames {
    pub(crate) fn publish(&mut self, name: NameId, child: impl Fn(NameId, &str) -> Option<NameId>) {
        let Some(nat) = child(NameId(0), "Nat") else {
            return;
        };
        for (role, slot) in [
            ("pow", &mut self.power),
            ("mul", &mut self.mul),
            ("add", &mut self.add),
        ] {
            if child(nat, role) == Some(name) {
                *slot = Some(name);
            }
        }
    }
}

impl Checker<'_> {
    fn power_operand(&mut self, term: Id, fuel: usize) -> Checked<Option<Node>> {
        if self.loose[term] != 0 {
            return Ok(None);
        }
        if matches!(self.nodes[term], Node::Nat(..)) {
            return Ok(Some(self.nodes[term]));
        }
        let reduced = self.whnf_head(term, fuel, true)?;
        Ok(Some(self.nodes[reduced]))
    }

    fn power_equations(
        &mut self,
        [nat, zero, succ]: [NameId; 3],
        [add, mul, pow]: [NameId; 3],
        levels: usize,
        fuel: usize,
    ) -> Checked<bool> {
        let nat = self.monomorphic(nat);
        let unary = self.intern(Node::Pi(nat, nat));
        let binary = self.intern(Node::Pi(nat, unary));
        for operation in [add, mul, pow] {
            let Some(decl) = self.declarations.get(&operation) else {
                return Ok(false);
            };
            if !decl.params.is_empty()
                || decl.body.is_none()
                || decl.inductive.is_some()
                || decl.recursor.is_some()
                || self.instance(decl.ty, &[], levels)? != binary
            {
                return Ok(false);
            }
        }
        let ops = power::Operations {
            zero: self.monomorphic(zero),
            succ: self.monomorphic(succ),
            add: self.monomorphic(add),
            mul: self.monomorphic(mul),
            pow: self.monomorphic(pow),
        };
        let base = self.intern(Node::Var(1));
        let index = self.intern(Node::Var(0));
        let equations = ops.equations(base, index, |function, arg| {
            self.intern(Node::App(function, arg))
        });
        let depth = self.context.len();
        self.context.extend([nat, nat]);
        let result = self.without_native(|checker| {
            for (left, right) in equations {
                if !checker.defeq(left, right, fuel)? {
                    return Ok(false);
                }
            }
            Ok(true)
        });
        self.context.truncate(depth);
        result
    }

    pub(super) fn reduce_power(
        &mut self,
        name: NameId,
        levels: usize,
        args: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let roles = &self.arena.powers;
        let (Some(add), Some(mul), [base, exponent]) = (roles.add, roles.mul, args) else {
            return Ok(None);
        };
        if roles.power != Some(name) || !self.levels[levels].is_empty() || self.families.is_some() {
            return Ok(None);
        }
        let Some(Node::Nat(nat, zero, succ, base)) = self.power_operand(*base, fuel)? else {
            return Ok(None);
        };
        let Some(Node::Nat(owner, first, second, exponent)) =
            self.power_operand(*exponent, fuel)?
        else {
            return Ok(None);
        };
        if (nat, zero, succ) != (owner, first, second) {
            return Ok(None);
        }
        let number = |digits: Id| {
            let bytes = &self.digits[digits];
            if bytes.len() > 20 {
                return None;
            }
            std::str::from_utf8(bytes).ok()?.parse::<u64>().ok()
        };
        let (Some(base), Some(exponent)) = (number(base), number(exponent)) else {
            return Ok(None);
        };
        let result = power::reduce(base, exponent, || {
            self.remaining = self.remaining.checked_sub(12).ok_or(LIMIT)?;
            self.power_equations([nat, zero, succ], [add, mul, name], levels, fuel)
        })?;
        let Some(result) = result else {
            return Ok(None);
        };
        if self.remaining < 20 {
            return Err(LIMIT);
        }
        self.literal(nat, zero, succ, result.to_string().into_bytes())
            .map(Some)
    }
}
