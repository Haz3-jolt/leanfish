set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
lean --version | grep -F 4b0b4e960f459d46bcc702df65fcda065cba602f
lean tests/fixtures/StringChecks.lean
for module in Strings ForgedStrings; do
    lean -R tests/fixtures -o "target/$module.olean" "tests/fixtures/$module.lean"
done
LEAN_PATH=target leanexport Strings -- sampleBytes escapedBytes emptyBytes > target/strings.ndjson
grep -E '"(strVal|byteArrayVal)"' target/strings.ndjson | sed -E 's/"ie":[0-9]+/"ie":7/' | cmp tests/fixtures/string-literals.ndjson -
LEAN_PATH=target leanexport --export-unsafe ForgedStrings -- String impossible ByteArray impossibleBytes > target/forged-strings.ndjson
test "$(grep -c '"safety":"unsafe"' target/forged-strings.ndjson)" = 2
grep -q '"strVal":"x"' target/forged-strings.ndjson
grep -q '"byteArrayVal":"ff"' target/forged-strings.ndjson
if lean tests/fixtures/BadStrings.lean > target/bad-strings.log 2>&1; then exit 1; fi
test "$(grep -c 'error: Type mismatch' target/bad-strings.log)" = 3

cargo build --release --locked
binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
LEANFISH_TEST_BIN="$binary" cargo test --locked string
for input in target/{strings,forged-strings}.ndjson; do
    status=0
    "$binary" < "$input" || status=$?
    test "$status" = 2
done
