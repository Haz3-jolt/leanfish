use super::{Checked, Checker, Id, LIMIT, NameId, Node};
use crate::level::{Level, LevelId};
use crate::term::{Expr, ExprId};

mod ble;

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

#[derive(Default)]
pub(crate) struct Native {
    comparison: Option<Comparison>,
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
        if let Some(nat) = family("Nat", "zero", "succ")
            && child(nat.owner, "ble") == Some(name)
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
        Ok(None)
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
        matches!(self.arena.get(term), Expr::Const {name, levels} if *name == expected && levels.is_empty())
    }

    fn checked_family(&self, family: Family, recursive: bool) -> Option<()> {
        let plain = |name| {
            self.declarations.get(&name).filter(|decl| {
                decl.params.is_empty() && decl.body.is_none() && decl.recursor.is_none()
            })
        };
        let owner = plain(family.owner)?;
        let info = owner.inductive.as_deref()?;
        let rec = self.declarations.get(&family.rec)?;
        let [first, second] = info.constructors.as_slice() else {
            return None;
        };
        if !matches!(self.arena.get(owner.ty), Expr::Sort(level)
            if matches!(self.arena.levels.get(*level), Some(Level::Succ(LevelId::ZERO))))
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
            let Expr::Pi { domain, body } = *self.arena.get(ty) else {
                return None;
            };
            (self.plain_constant(domain, family.owner) && self.plain_constant(body, family.owner))
                .then_some(())
        } else {
            self.plain_constant(ty, family.owner).then_some(())
        }
    }

    fn authenticate_ble(&mut self, op: Comparison, fuel: usize) -> Checked<bool> {
        let decl = self.lookup(op.head)?;
        if self.checked_family(op.nat, true).is_none()
            || self.checked_family(op.boolean, false).is_none()
            || decl.body.is_none()
            || !decl.params.is_empty()
        {
            return Ok(false);
        }
        let nat = self.monomorphic(op.nat.owner);
        let boolean = self.monomorphic(op.boolean.owner);
        let unary = self.intern(Node::Pi(nat, boolean));
        let ty = self.intern(Node::Pi(nat, unary));
        if self.lower(decl.ty, fuel)? != ty {
            return Ok(false);
        }
        let head = self.monomorphic(op.head);
        let zero = self.monomorphic(op.nat.first);
        let succ = self.monomorphic(op.nat.second);
        let left = self.intern(Node::Var(1));
        let right = self.intern(Node::Var(0));
        let next_left = self.intern(Node::App(succ, left));
        let next_right = self.intern(Node::App(succ, right));
        let yes = self.monomorphic(op.boolean.second);
        let no = self.monomorphic(op.boolean.first);
        let depth = self.context.len();
        self.context.extend([nat, nat]);
        let mut apply = |first, second| {
            let partial = self.intern(Node::App(head, first));
            self.intern(Node::App(partial, second))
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
        let Some(op) = self.arena.native.comparison else {
            return Ok(None);
        };
        let [left, right] = *args else {
            return Ok(None);
        };
        if name != op.head
            || !self.levels[levels].is_empty()
            || self.loose[left] != 0
            || self.loose[right] != 0
            || self.ble_checked == Some(false)
        {
            return Ok(None);
        }
        #[cfg(test)]
        let before = self.remaining;
        if self.ble_checked.is_none() {
            let valid = self.without_native(|checker| checker.authenticate_ble(op, fuel))?;
            self.ble_checked = Some(valid);
            #[cfg(test)]
            eprintln!("ble auth={valid} work={}", before - self.remaining);
            if !valid {
                return Ok(None);
            }
        }
        let Some(left) = self.closed_nat(left, op.nat, fuel)? else {
            return Ok(None);
        };
        let Some(right) = self.closed_nat(right, op.nat, fuel)? else {
            return Ok(None);
        };
        let Some(result) = ble::compare(&left, &right) else {
            return Ok(None);
        };
        #[cfg(test)]
        eprintln!(
            "ble {} <= {}: {result} work={}",
            String::from_utf8_lossy(&left),
            String::from_utf8_lossy(&right),
            before - self.remaining
        );
        Ok(Some(self.monomorphic(if result {
            op.boolean.second
        } else {
            op.boolean.first
        })))
    }

    fn closed_nat(&mut self, mut term: Id, nat: Family, fuel: usize) -> Checked<Option<Vec<u8>>> {
        let mut successors = 0;
        let succ = self.monomorphic(nat.second);
        let mut digits = loop {
            let head = self.whnf_head(term, fuel, true)?;
            match self.nodes[head] {
                Node::Nat(owner, zero, succ, index)
                    if (owner, zero, succ) == (nat.owner, nat.first, nat.second) =>
                {
                    let digits = &self.digits[index];
                    self.remaining = self.remaining.checked_sub(digits.len()).ok_or(LIMIT)?;
                    break digits.clone();
                }
                Node::Const(name, levels)
                    if name == nat.first && self.levels[levels].is_empty() =>
                {
                    break vec![b'0'];
                }
                Node::App(function, arg) if function == succ => {
                    successors += 1;
                    term = arg;
                }
                _ => return Ok(None),
            }
        };
        for _ in 0..successors {
            self.remaining = self.remaining.checked_sub(digits.len()).ok_or(LIMIT)?;
            if ble::increment_with_carry(&mut digits) {
                digits.insert(0, b'1');
            }
        }
        Ok(Some(digits))
    }
}
