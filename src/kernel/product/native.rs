use super::{Checked, Checker, Id, LIMIT, NameId, Node};
use crate::level::{Level, LevelId};
use crate::natural::Magnitude;
use crate::term::{Expr, ExprId};

mod ble;
mod power;

#[derive(Clone, Copy)]
struct Family {
    owner: NameId,
    first: NameId,
    second: NameId,
    rec: NameId,
}

#[derive(Clone, Copy)]
struct Comparison {
    head: NameId,
    nat: Family,
    boolean: Family,
}

enum NatHead {
    Successor(Id),
    Digits(Vec<u8>),
}

#[derive(Default)]
pub(crate) struct Native {
    comparison: Option<Comparison>,
    power: Option<power::Power>,
}

impl Native {
    pub(crate) fn publish(&mut self, name: NameId, child: impl Fn(NameId, &str) -> Option<NameId>) {
        let family = |root, first, second| {
            let owner = child(NameId(0), root)?;
            Some(Family {
                owner,
                first: child(owner, first)?,
                second: child(owner, second)?,
                rec: child(owner, "rec")?,
            })
        };
        let Some(nat) = family("Nat", "zero", "succ") else {
            return;
        };
        if child(nat.owner, "pow") == Some(name)
            && let Some(add) = child(nat.owner, "add")
            && let Some(mul) = child(nat.owner, "mul")
        {
            self.power = Some(power::Power {
                nat,
                add,
                mul,
                name,
            });
        }
        if child(nat.owner, "ble") == Some(name)
            && let Some(boolean) = family("Bool", "false", "true")
        {
            self.comparison = Some(Comparison {
                head: name,
                nat,
                boolean,
            });
        }
    }
}

impl Checker<'_> {
    pub(super) fn native(
        &mut self,
        name: NameId,
        levels: usize,
        args: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        if self.native_disabled || self.families.is_some() {
            return Ok(None);
        }
        if let Some(result) = self.reduce_ble(name, levels, args, fuel)? {
            return Ok(Some(result));
        }
        self.reduce_power(name, levels, args, fuel)
    }

    pub(super) fn without_native<T>(
        &mut self,
        check: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<T> {
        let previous = std::mem::replace(&mut self.native_disabled, true);
        let result = check(self);
        self.native_disabled = previous;
        result
    }

    fn plain_constant(&self, term: ExprId, expected: NameId) -> bool {
        matches!(self.store.arena.get(term), Expr::Const {name, levels} if *name == expected && levels.is_empty())
    }

    fn checked_family(&self, family: Family, recursive: bool) -> Option<()> {
        let plain = |name| {
            self.store.declarations.get(&name).filter(|decl| {
                decl.params.is_empty() && decl.body.is_none() && decl.recursor.is_none()
            })
        };
        let owner = plain(family.owner)?;
        let info = owner.inductive.as_deref()?;
        let rec = self.store.declarations.get(&family.rec)?;
        let [first, second] = info.constructors.as_slice() else {
            return None;
        };
        if !matches!(self.store.arena.get(owner.ty), Expr::Sort(level)
            if matches!(self.store.arena.levels.get(*level), Some(Level::Succ(LevelId::ZERO))))
            || info.family != family.owner
            || info.num_params != 0
            || info.num_indices != 0
            || info.num_motives != 1
            || info.num_minors != 2
            || info.has_eta
            || info.has_projections
            || info.k
            || first.name != family.first
            || first.num_fields != 0
            || first.rhs.is_none()
            || second.name != family.second
            || second.num_fields != usize::from(recursive)
            || second.rhs.is_none()
            || rec.params.len() != 1
            || rec.body.is_some()
            || rec.inductive.as_deref() != Some(info)
            || !self.plain_constant(plain(first.name)?.ty, family.owner)
        {
            return None;
        }
        let ty = plain(second.name)?.ty;
        if recursive {
            let Expr::Pi { domain, body } = *self.store.arena.get(ty) else {
                return None;
            };
            (self.plain_constant(domain, family.owner) && self.plain_constant(body, family.owner))
                .then_some(())
        } else {
            self.plain_constant(ty, family.owner).then_some(())
        }
    }

    fn monomorphic(&mut self, name: NameId) -> Id {
        self.store.intern(Node::Const(name, 0))
    }

    fn authenticate_ble(&mut self, op: Comparison, fuel: usize) -> Checked<bool> {
        let decl = self.lookup(op.head)?;
        if !matches!(&self.store.arena.nat, Some(nat)
            if nat.constants() == [op.nat.owner, op.nat.first, op.nat.second])
            || self.checked_family(op.nat, true).is_none()
            || self.checked_family(op.boolean, false).is_none()
            || decl.body.is_none()
            || !decl.params.is_empty()
        {
            return Ok(false);
        }
        let nat = self.monomorphic(op.nat.owner);
        let boolean = self.monomorphic(op.boolean.owner);
        let unary = self.store.intern(Node::Pi(nat, boolean));
        let ty = self.store.intern(Node::Pi(nat, unary));
        if self.instance(decl.ty, decl, 0)? != ty {
            return Ok(false);
        }
        let head = self.store.intern(Node::Definition(op.head, 0));
        let zero = self.monomorphic(op.nat.first);
        let succ = self.monomorphic(op.nat.second);
        let left = self.store.intern(Node::Var(1));
        let right = self.store.intern(Node::Var(0));
        let next_left = self.store.intern(Node::App(succ, left));
        let next_right = self.store.intern(Node::App(succ, right));
        let yes = self.monomorphic(op.boolean.second);
        let no = self.monomorphic(op.boolean.first);
        let depth = self.context.len();
        self.context.extend([nat, nat]);
        let mut apply = |first, second| {
            let partial = self.store.intern(Node::App(head, first));
            self.store.intern(Node::App(partial, second))
        };
        let base = apply(zero, right);
        let other = apply(next_left, zero);
        let step = apply(next_left, next_right);
        let smaller = apply(left, right);
        let result = (|| {
            Ok(self.whnf(base, fuel)? == yes
                && self.whnf(other, fuel)? == no
                && self.defeq(step, smaller, fuel)?)
        })();
        self.context.truncate(depth);
        result
    }

    fn reduce_ble(
        &mut self,
        name: NameId,
        levels: usize,
        args: &[Id],
        fuel: usize,
    ) -> Checked<Option<Id>> {
        let Some(op) = self.store.arena.native.comparison else {
            return Ok(None);
        };
        let [mut left, mut right] = *args else {
            return Ok(None);
        };
        if name != op.head
            || !self.store.levels[levels].is_empty()
            || self.store.loose[left] != 0
            || self.store.loose[right] != 0
            || self.ble_checked == Some(false)
        {
            return Ok(None);
        }
        #[cfg(test)]
        let before = self.store.remaining;
        if self.ble_checked.is_none() {
            let valid = self.without_native(|checker| checker.authenticate_ble(op, fuel))?;
            self.ble_checked = Some(valid);
            #[cfg(test)]
            eprintln!("ble auth={valid} work={}", before - self.store.remaining);
            if !valid {
                return Ok(None);
            }
        }
        let (left, right) = loop {
            let Some(first) = self.nat_head(left, op.nat, fuel)? else {
                return Ok(None);
            };
            if matches!(&first, NatHead::Digits(value) if value == b"0") {
                #[cfg(test)]
                eprintln!("ble 0 <= _: true work={}", before - self.store.remaining);
                return Ok(Some(self.monomorphic(op.boolean.second)));
            }
            let Some(second) = self.nat_head(right, op.nat, fuel)? else {
                return Ok(None);
            };
            let (term, literal, successor_left) = match (first, second) {
                (NatHead::Successor(first), NatHead::Successor(second)) => {
                    left = first;
                    right = second;
                    continue;
                }
                (NatHead::Digits(first), NatHead::Digits(second)) => break (first, second),
                (NatHead::Successor(term), NatHead::Digits(value)) => (term, value, true),
                (NatHead::Digits(value), NatHead::Successor(term)) => (term, value, false),
            };
            let limit = ble::cancellation_limit(&literal, successor_left);
            let Some(head) = self.expose_successors(term, op.nat, fuel, limit)? else {
                return Ok(None);
            };
            let NatHead::Digits(digits) = head else {
                if successor_left {
                    #[cfg(test)]
                    eprintln!(
                        "ble succ _ <= 0: false work={}",
                        before - self.store.remaining
                    );
                    return Ok(Some(self.monomorphic(op.boolean.first)));
                }
                #[cfg(test)]
                eprintln!("ble 0 <= _: true work={}", before - self.store.remaining);
                return Ok(Some(self.monomorphic(op.boolean.second)));
            };
            if successor_left {
                break (digits, literal);
            }
            break (literal, digits);
        };
        let Some(result) = ble::compare(&left, &right) else {
            return Ok(None);
        };
        #[cfg(test)]
        eprintln!(
            "ble {} <= {}: {result} work={}",
            String::from_utf8_lossy(&left),
            String::from_utf8_lossy(&right),
            before - self.store.remaining
        );
        Ok(Some(self.monomorphic(if result {
            op.boolean.second
        } else {
            op.boolean.first
        })))
    }

    fn charge_digits(remaining: &mut usize, count: usize) -> Checked<()> {
        *remaining = remaining.checked_sub(count).ok_or(LIMIT)?;
        Ok(())
    }

    fn nat_head(&mut self, term: Id, nat: Family, fuel: usize) -> Checked<Option<NatHead>> {
        let succ = self.monomorphic(nat.second);
        let head = self.whnf(term, fuel)?;
        match self.store.nodes[head] {
            Node::Nat(value) if value.family == nat.owner => {
                let small;
                let digits = match value.value {
                    Magnitude::Small(number) => {
                        small = number.to_string();
                        small.as_bytes()
                    }
                    Magnitude::Interned(index) => self
                        .store
                        .arena
                        .naturals
                        .digits(&self.store.predecessors, index)?,
                };
                Self::charge_digits(&mut self.store.remaining, digits.len())?;
                Ok(Some(NatHead::Digits(digits.to_vec())))
            }
            Node::Const(name, levels)
                if name == nat.first && self.store.levels[levels].is_empty() =>
            {
                Ok(Some(NatHead::Digits(vec![b'0'])))
            }
            Node::App(function, arg) if function == succ => Ok(Some(NatHead::Successor(arg))),
            _ => Ok(None),
        }
    }

    fn expose_successors(
        &mut self,
        mut term: Id,
        nat: Family,
        fuel: usize,
        limit: Option<usize>,
    ) -> Checked<Option<NatHead>> {
        let mut successors = 1;
        let mut digits = loop {
            if Some(successors) == limit {
                return Ok(Some(NatHead::Successor(term)));
            }
            match self.nat_head(term, nat, fuel)? {
                Some(NatHead::Digits(value)) => break value,
                Some(NatHead::Successor(arg)) => {
                    successors += 1;
                    term = arg;
                }
                None => return Ok(None),
            }
        };
        for _ in 0..successors {
            Self::charge_digits(&mut self.store.remaining, digits.len())?;
            if ble::increment_with_carry(&mut digits) {
                digits.insert(0, b'1');
            }
        }
        Ok(Some(NatHead::Digits(digits)))
    }
}
