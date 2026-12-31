set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F '4b0b4e960f459d46bcc702df65fcda065cba602f'
mkdir -p target
work=$(mktemp -d target/nested.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean -R tests/fixtures -o "$work/Nested.olean" tests/fixtures/Nested.lean
leanexport Nested -- Tree >"$work/tree.ndjson"
leanexport Nested -- Grove >"$work/grove.ndjson"
cmp tests/fixtures/nested.ndjson "$work/tree.ndjson"
leanchecker --from-export "$work/tree.ndjson"
leanchecker --from-export "$work/grove.ndjson"

errors="$work/errors"
status=0
lean tests/fixtures/BadNested.lean >"$errors" 2>&1 || status=$?
test "$status" = 1
test "$(grep -c 'error(lean.inductiveParamMismatch)' "$errors")" = 2
grep -F 'Twisted (Twisted α)' "$errors"
grep -F 'Swapped β α' "$errors"
grep -F 'error: (kernel)' "$errors" | grep -F 'non positive occurrence'
test "$(grep -Fc 'error: (kernel) mutually defined inductive types must live in the same universe' "$errors")" = 2
test "$(grep -c ': error' "$errors")" = 5

cargo build --release --locked --bin leanfish --example nested
release="${CARGO_TARGET_DIR:-target}/release"
"$release/examples/nested" <"$work/tree.ndjson" 2>"$work/tree.log"
"$release/examples/nested" <"$work/grove.ndjson" 2>"$work/grove.log"
grep -F 'position: 0' "$work/tree.log"
grep -F 'position: 1' "$work/grove.log"
grep -Fq 'arguments: [Parameter(0), Recursive]' "$work/grove.log"
LEANFISH_TEST_BIN="$release/leanfish" cargo test --locked --test nested
