set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
probe=$(mktemp -d target/structure-probe.XXXXXXXX)
trap 'rm -rf "$probe"' EXIT
git archive ae636c899f8ed817916010a0ebf605fb1e73d16f | tar xf - -C "$probe"
git archive 819de3d13e252a7ee3ee6ef25ca6a448ba567be1 src/export/inductive{.rs,/arity.rs} | tar xf - -C "$probe"
git show 4fb59eecbc5fabbcd24c17b6c49465d370773d50:src/export.rs > "$probe/base.rs"
git show 819de3d13e252a7ee3ee6ef25ca6a448ba567be1:src/export.rs > "$probe/structural.rs"
git merge-file "$probe/src/export.rs" "$probe/base.rs" "$probe/structural.rs"
cp -r src/export/structure{.rs,} "$probe/src/export/"
cp tests/structures/reviewed.rs "$probe/src/export/"
cp tests/fixtures/{nbox,magma}.ndjson "$probe/tests/fixtures/"
printf '\n#[cfg(test)] mod structure;\n#[cfg(test)] mod reviewed;\n' >> "$probe/src/export.rs"
printf '\n#[cfg(test)] impl Levels { pub fn get(&self, id: LevelId) -> Option<Level> { self.0.get((id.0 as usize).checked_sub(1)?).copied() } }\n' >> "$probe/src/level.rs"
if [[ $# == 1 ]]; then
    STRUCTURE_INPUT=$(realpath "$1")
    export STRUCTURE_INPUT
fi
cargo test --manifest-path "$probe/Cargo.toml" --target-dir "$probe/build" --locked --lib export::reviewed -- --nocapture
