set -euo pipefail
cd "$(dirname "$0")/.."
if [[ ${1:-} == --frontier ]]; then
    export STRUCTURE_INPUT=${2:?expected an export path}
    exec cargo test --locked --lib structures::semantic_frontier -- --exact --nocapture
fi
if [[ ${1:-} == --fixtures ]]; then
    exec cargo test --release --locked --lib structures::
fi
[[ $# == 0 ]]
bin=$(lean --print-prefix)/bin
[[ $("$bin/lean" --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
"$bin/lean" --version
mkdir -p target
directory=$(mktemp -d target/structures.XXXXXXXX)
trap 'rm -rf "$directory"' EXIT
"$bin/lean" -R tests/fixtures -o "$directory/Structures.olean" tests/fixtures/Structures.lean
LEAN_PATH="$directory" "$bin/leanexport" Structures -- Parcel Combine unpack prefer > "$directory/structures.ndjson"
cmp tests/fixtures/structures.ndjson "$directory/structures.ndjson"
LEAN_PATH="$directory" "$bin/leanexport" Structures -- Zero Add Eq > "$directory/zero-add-eq.ndjson"
cmp tests/fixtures/zero-add-eq.ndjson "$directory/zero-add-eq.ndjson"
if "$bin/lean" tests/fixtures/BadStructures.lean > "$directory/errors" 2>&1; then
    echo 'Lean accepted the invalid structures' >&2
    exit 1
fi
grep -E 'error: .*Hidden\.mk.*non positive occurrence' "$directory/errors"
grep -E 'error: Invalid universe level in constructor .*Small\.mk' "$directory/errors"
cargo test --locked --lib structures::
