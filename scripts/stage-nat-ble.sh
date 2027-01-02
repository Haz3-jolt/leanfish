set -euo pipefail
cd "$(dirname "$0")/.."
trial=${1:-target/operator-inputs/trial332}
mkdir -p target
work=$(mktemp -d "$PWD/target/ble.XXXXXXXX")
if [[ $trial == --check-native ]]; then
    trap 'rm -rf "$work"' EXIT
else
    cp -R "$trial"/{Cargo.toml,Cargo.lock,src,tests,examples} "$work/"
    patch --quiet --fuzz=0 -d "$work" -p1 <<'PATCH'
--- a/src/kernel/product.rs
+++ b/src/kernel/product.rs
@@ -414,2 +414,5 @@
-    checker.check(declaration.value, declaration.ty)
+    let result = checker.check(declaration.value, declaration.ty);
+    #[cfg(test)]
+    eprintln!("declaration {:?} remaining={} {result:?}", declaration.name, checker.remaining);
+    result
 }
PATCH
    if [[ ${2:-} == --baseline ]]; then
        printf '%s\n' "$work"
        exit 0
    fi
fi
native=src/kernel/product/native
mkdir -p "$work/$native"
cp "$native/ble.rs" "$work/$native/"
sed 's/self\.store\./self./g' "$native.rs" > "$work/$native.rs"
patch --quiet --fuzz=0 -d "$work" -p1 <<'PATCH'
--- a/src/kernel/product/native.rs
+++ b/src/kernel/product/native.rs
@@ -2,3 +2,2 @@
 use crate::level::{Level, LevelId};
-use crate::natural::Magnitude;
 use crate::term::{Expr, ExprId};
@@ -7,1 +5,0 @@
-mod power;
@@ -31,3 +29,2 @@
     comparison: Option<Comparison>,
-    power: Option<power::Power>,
 }
@@ -49,12 +46,1 @@
-        if child(nat.owner, "pow") == Some(name)
-            && let Some(add) = child(nat.owner, "add")
-            && let Some(mul) = child(nat.owner, "mul")
-        {
-            self.power = Some(power::Power {
-                nat,
-                add,
-                mul,
-                name,
-            });
-        }
         if child(nat.owner, "ble") == Some(name)
@@ -83,5 +69,2 @@
-        if let Some(result) = self.reduce_ble(name, levels, args, fuel)? {
-            return Ok(Some(result));
-        }
-        self.reduce_power(name, levels, args, fuel)
+        self.reduce_ble(name, levels, args, fuel)
     }
@@ -150,10 +133,4 @@
-    fn monomorphic(&mut self, name: NameId) -> Id {
-        self.intern(Node::Const(name, 0))
-    }
-
     fn authenticate_ble(&mut self, op: Comparison, fuel: usize) -> Checked<bool> {
         let decl = self.lookup(op.head)?;
-        if !matches!(&self.arena.nat, Some(nat)
-            if nat.constants() == [op.nat.owner, op.nat.first, op.nat.second])
-            || self.checked_family(op.nat, true).is_none()
+        if self.checked_family(op.nat, true).is_none()
             || self.checked_family(op.boolean, false).is_none()
@@ -169,5 +146,5 @@
-        if self.instance(decl.ty, decl, 0)? != ty {
+        if self.lower(decl.ty, fuel)? != ty {
             return Ok(false);
         }
-        let head = self.intern(Node::Definition(op.head, 0));
+        let head = self.monomorphic(op.head);
         let zero = self.monomorphic(op.nat.first);
@@ -300,19 +277,9 @@
-        let head = self.whnf(term, fuel)?;
+        let head = self.whnf_head(term, fuel, true)?;
         match self.nodes[head] {
-            Node::Nat(value) if value.family == nat.owner => {
-                let small;
-                let digits = match value.value {
-                    Magnitude::Small(number) => {
-                        small = number.to_string();
-                        small.as_bytes()
-                    }
-                    Magnitude::Interned(index) => self
-                        .store
-                        .arena
-                        .naturals
-                        .digits(&self.predecessors, index)?,
-                };
-                Self::charge_digits(&mut self.remaining, digits.len())?;
-                Ok(Some(NatHead::Digits(digits.to_vec())))
+            Node::Nat(owner, zero, succ, index)
+                if (owner, zero, succ) == (nat.owner, nat.first, nat.second) =>
+            {
+                Self::charge_digits(&mut self.remaining, self.digits[index].len())?;
+                Ok(Some(NatHead::Digits(self.digits[index].clone())))
             }
             Node::Const(name, levels)
PATCH
if [[ $trial == --check-native ]]; then
    cmp "$native/ble.rs" "$work/$native/ble.rs"
    [[ $(grep '^mod ' "$work/$native.rs") == 'mod ble;' ]]
    grep -Fq 'self.reduce_ble(' "$work/$native.rs"
    if grep -E 'power|"pow"' "$work/$native.rs"; then exit 1; fi
    exit 0
fi
patch --quiet --fuzz=0 -d "$work" -p1 <<'PATCH'
--- a/src/term.rs
+++ b/src/term.rs
@@ -146,2 +146,3 @@
 pub struct Arena {
+    pub(crate) native: crate::kernel::product::native::Native,
     expressions: Vec<Expr>,
--- a/src/export.rs
+++ b/src/export.rs
@@ -573,2 +573,6 @@
+    pub(crate) fn child(&self, parent: NameId, child: &str) -> Option<NameId> {
+        self.canonical.get(&(parent, Component::Str(child.to_owned()))).copied()
+    }
+
     fn name(&self, index: u32) -> Result<NameId, CheckError> {
         self.names
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -69,2 +69,5 @@
+        if body.is_some() {
+            arena.native.publish(declaration.name, |parent, child| decoder.child(parent, child));
+        }
         declarations.insert(
             declaration.name,
--- a/src/kernel/product.rs
+++ b/src/kernel/product.rs
@@ -7,2 +7,3 @@
+pub(crate) mod native;
 mod projection;
 mod conversion;
@@ -143,2 +144,4 @@
+    native_disabled: bool,
+    ble_checked: Option<bool>,
     remaining: usize,
 }
@@ -166,2 +169,4 @@
+            native_disabled: false,
+            ble_checked: None,
             remaining: 100_000,
         })
--- a/src/kernel/product/conversion.rs
+++ b/src/kernel/product/conversion.rs
@@ -221,2 +221,6 @@
-    pub(super) fn whnf(&mut self, mut term: Id, fuel: usize) -> Checked<Id> {
+    pub(super) fn whnf(&mut self, term: Id, fuel: usize) -> Checked<Id> {
+        self.whnf_head(term, fuel, false)
+    }
+
+    pub(super) fn whnf_head(&mut self, mut term: Id, fuel: usize, stop_at_literal: bool) -> Checked<Id> {
         let fuel=self.step(fuel)?;
@@ -232,5 +236,10 @@
+                Node::Nat(..) if stop_at_literal => return Ok(term),
                 Node::Nat(n,z,s,id) => self.expose(n,z,s,id)?,
                 Node::Const(name, levels) => {
                     let decl = self.lookup(name)?;
                     if let Some(body) = decl.body {
+                        if let Some(result) = self.native(name, levels, &args, fuel)? {
+                            term = result;
+                            continue;
+                        }
                         self.instance(body, &decl.params, levels)?
PATCH
printf '%s\n' "$work"
