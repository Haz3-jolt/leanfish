set -euo pipefail
cd "$(dirname "$0")/.."
trial=${1:-target/operator-inputs/trial332}
mkdir -p target
work=$(mktemp -d "$PWD/target/ble.XXXXXXXX")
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
cp -R src/kernel/product/{native.rs,native} "$work/src/kernel/product/"
cd "$work"
patch --quiet --fuzz=0 -p1 <<'PATCH'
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
