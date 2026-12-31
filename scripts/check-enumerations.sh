set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F '4.38.0-rc1'
mkdir -p target
lean -R tests/fixtures -o target/Enumerations.olean tests/fixtures/Enumerations.lean
export LEAN_PATH=target
if lean tests/fixtures/BadEnumerations.lean >target/bad-enumerations.log 2>&1; then
    exit 1
fi
for line in 3 5 7 9 11; do
    grep -E "BadEnumerations.lean:$line:[0-9]+: error:" target/bad-enumerations.log
done
leanexport Enumerations -- VoidToken Switch Signal ChoiceProof >target/enumerations.ndjson
head -1 target/enumerations.ndjson | grep -F '4b0b4e960f459d46bcc702df65fcda065cba602f'
cargo test --locked --lib enumeration
cargo test --locked --lib inspect_enumerations -- --ignored --nocapture \
    <target/enumerations.ndjson >target/enumerations.log
test "$(grep -c '^isolated group:' target/enumerations.log)" -eq 4
test "$(grep -Fxc 'isolated group: Ok(())' target/enumerations.log)" -eq 4
cargo build --locked --release
status=0
"${CARGO_TARGET_DIR:-target}/release/leanfish" <target/enumerations.ndjson || status=$?
test "$status" -eq 2
