set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
mkdir -p target
work=$(mktemp -d "$PWD/target/power.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp -R "${1:-target/operator-inputs/trial332}/." "$work/"
export CARGO_TARGET_DIR="$work/target"
lean tests/fixtures/NatPower.lean
export WIDTH_EXPORT="$work/width.ndjson"
leanexport Init -- Nat.pow BitVec.ofNatLT UInt32.size > "$WIDTH_EXPORT"
product=src/kernel/product
cp "$product/power.rs" "$work/$product/"
mkdir "$work/$product/power"
cp "$product/power/tests.rs" "$work/$product/power/"
for module in adapter replay; do
    cp "$product/power/$module.rs" "$work/$product/power_$module.rs"
done
prefix="$PWD/target/operator-inputs/mathlib-11260.ndjson"
cd "$work"
python3 - <<'PY'
from pathlib import Path

def edit(path, old, new):
    file = Path('src', path + '.rs')
    text = file.read_text()
    assert text.count(old) == 1, (file, old)
    file.write_text(text.replace(old, new))

product = 'kernel/product'
conversion = product + '/conversion'
edit(product, 'mod projection;', '''mod projection;
mod power;
pub(crate) mod power_adapter;
#[cfg(test)] mod power_replay;''')
edit(product, '    remaining: usize,', '    remaining: usize,\n    validating: bool,')
edit(product, 'context: Vec::new(),', 'context: Vec::new(), validating: false,')
edit(product, '    fn lookup(&self, name:', '''    fn without_native<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let previous = std::mem::replace(&mut self.validating, true);
        let result = check(self);
        self.validating = previous;
        result
    }
    fn lookup(&self, name:''')
edit('term', 'pub struct Arena {', '''pub struct Arena {
    pub(crate) powers: crate::kernel::product::power_adapter::PowerNames,''')
edit('lib', '    let mut arena = term::Arena::default();', '''
    check_into(decoder, cache, declarations, &mut term::Arena::default())
}
fn check_into<R: BufRead>(decoder: &mut export::Decoder<R>, cache: &mut kernel::PrefixCache,
    declarations: &mut Declarations, mut arena: &mut term::Arena) -> Result<(), CheckError> {''')
edit('lib', '        declarations.insert(', '''        if body.is_some() {
            arena.powers.publish(declaration.name, |parent, part| decoder.child(parent, part));
        }
        declarations.insert(''')
edit('export', '    fn name(&self, index:', '''    pub(crate) fn child(&self, parent: NameId, part: &str) -> Option<NameId> {
        self.canonical.get(&(parent, Component::Str(part.to_owned()))).copied()
    }
    fn name(&self, index:''')
edit(conversion, 'fn whnf(&mut self, mut term: Id, fuel: usize) -> Checked<Id> {', '''fn whnf(&mut self, term: Id, fuel: usize) -> Checked<Id> {
        self.whnf_head(term, fuel, false)
    }
    pub(super) fn whnf_head(&mut self, mut term: Id, fuel: usize, keep_literal: bool) -> Checked<Id> {''')
edit(conversion, 'Node::Nat(n,z,s,id) =>', '''Node::Nat(..) if keep_literal => return Ok(term),
                Node::Nat(n,z,s,id) =>''')
edit(conversion, 'if let Some(body) = decl.body {', '''if let Some(body) = decl.body {
                        if !self.validating && let Some(result) = self.reduce_power(name, levels, &args, fuel)? {
                            term = result;
                            continue;
                        }''')
edit(conversion, '''let left = self.whnf(left, fuel)?;
        let right = self.whnf(right, fuel)?;''', '''let mut left = self.whnf_head(left, fuel, true)?;
        let mut right = self.whnf_head(right, fuel, true)?;
        match (self.nodes[left], self.nodes[right]) {
            (Node::Nat(..), Node::Nat(..)) => return Ok(left == right),
            (Node::Nat(..), _) => left = self.whnf(left, fuel)?,
            (_, Node::Nat(..)) => right = self.whnf(right, fuel)?,
            _ => {}
        }''')
PY
cargo test --release --locked --lib kernel::product::power -- --nocapture
if [[ -f $prefix ]]; then
    echo "$prefix" | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
fi
