set -euo pipefail
cd "$(dirname "$0")/.."
inputs=$PWD/target/operator-inputs
prefix=$inputs/mathlib-11086.ndjson
[[ $# == 0 || $# == 1 && $1 == --integrated-only ]]
if [[ $# == 0 ]]; then
    test "$(wc -l < "$prefix")" = 11086
fi
work=$(mktemp -d target/nested-replay.XXXXXXXX)
echo "Scratch trees: $work"
formation=src/export/inductive/formation
patch=scripts/nested-production.patch
stack=$work/integrated
cp -R "$inputs/integrated" "$stack"
git archive 264023d2 examples/nested examples/recursive/main.rs tests/nested.rs \
    tests/fixtures/{nested.ndjson,Nested.lean,BadNested.lean} scripts/{check-nested.sh,check-arena.py} | tar -xC "$stack"
git archive 27b7b63d examples/nested_aux tests/nested_aux.rs \
    tests/fixtures/{NestedAux.lean,BadNestedAux.lean} | tar -xC "$stack"
cp -R "$formation" "$stack/$formation"
cp tests/fixtures/NestedProduction.lean "$stack/tests/fixtures/"
cp scripts/check-nested-production.sh "$stack/scripts/"
git apply --directory="$stack" "$patch"

progress() {
    echo "$prefix" | cargo test --release --locked --lib structures::frozen_progress \
        -- --ignored --exact --nocapture | tee progress.log
    grep -F "first unsupported $1" progress.log
}

(
    cd "$stack"
    export CARGO_TARGET_DIR=$PWD/target
    cargo fmt --all -- --check
    cargo clippy --locked --workspace --all-targets -- -D warnings
    cargo test --locked --workspace
    bash scripts/check-enumerations.sh --fixtures
    bash scripts/check-structures.sh --fixtures
    bash scripts/check-release.sh target/release/leanfish
    bash scripts/test-kani-concurrency.sh
    bash scripts/setup-kani.sh
    bash scripts/check-proof.sh
    if [[ $# == 0 ]]; then
        progress '352 natVal: expression'
    fi
)
if [[ $# == 1 ]]; then
    exit 0
fi

control=$work/control
candidate=$work/candidate
cp -R "$inputs/trial332" "$control"
hooks=(src/term.rs src/export/inductive.rs "$formation.rs" src/export/inductive/schema.rs)
git show 669451bf:scripts/nested-production.patch | git apply --reverse --directory="$control" \
    "${hooks[@]/#/--include=$control/}" -
cp -R "$control" "$candidate"
git apply --directory="$candidate" "${hooks[@]/#/--include=$candidate/}" "$patch"
cp -R "$stack/$formation/." "$candidate/$formation/"
git apply --directory="$candidate" - <<'PATCH'
--- a/src/export/inductive/formation/nested/discover.rs
+++ b/src/export/inductive/formation/nested/discover.rs
@@ -54,3 +54,6 @@
         let mut checker = Checker::new(self.terms.arena, self.declarations, &family.params)?;
-        checker.push_telescope(prefix, parameters)?;
+        self.terms.uniform(parameters, prefix.to_vec())?;
+        for &domain in prefix {
+            checker.push_type(domain)?;
+        }
         Ok((domains.split_off(parameters.len()), result))
PATCH
(
    cd "$control"
    export CARGO_TARGET_DIR=$PWD/target
    progress '9824 inductive: nested inductive recursors'
)
head -n 9824 "$prefix" > "$work/syntax.ndjson"
export MATHLIB_PREFIX=$PWD/$work/syntax.ndjson
(
    cd "$candidate"
    export CARGO_TARGET_DIR=$PWD/target
    progress '11086 thm: work budget'
    cargo test --release --locked --lib export::inductive::formation::nested::tests::syntax_registration_is_atomic \
        -- --ignored --exact | grep -F 'test result: ok. 1 passed;'
)
