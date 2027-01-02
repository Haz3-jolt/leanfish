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
python3 -B - "$release/leanfish" "$work/tree.ndjson" <<'PY'
import runpy
import sys

checked_declarations = runpy.run_path("scripts/check-arena.py")["checked_declarations"]
with open(sys.argv[2], "rb") as tree:
    if checked_declarations(sys.argv[1], tree) != 4:
        sys.exit("expected only Chain, its two constructors and its recursor")
PY
LEANFISH_TEST_BIN="$release/leanfish" cargo test --locked --test nested
