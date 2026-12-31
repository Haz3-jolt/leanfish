set -euo pipefail
if [[ ${1:-} == --frontier ]]; then
    exec python3 "$(dirname "$0")/structure-frontier.py" "${@:2}"
fi
cd "$(dirname "$0")/.."
if [[ ${1:-} == --fixtures ]]; then
    cargo build --release --locked --bin leanfish
    binary=${CARGO_TARGET_DIR:-target}/release/leanfish
    probe() {
        bash scripts/check-structures.sh --frontier "$1" "$binary"
    }
    frontier=$(probe tests/fixtures/zero-add-eq.ndjson)
    grep -F 'accepted_inductive_prefix=43' <<< "$frontier"
    grep -F 'accepted_inductive_prefix=81' <<< "$frontier"
    grep -F 'parsed=unavailable verified=unavailable first_unsupported=122 variant=inductive reason=structure shape' <<< "$frontier"
    "$binary" < tests/fixtures/structures.ndjson
    "$binary" < tests/fixtures/nbox.ndjson
    {
        cat tests/fixtures/identity31.ndjson
        echo '{"inductive":{"types":[],"ctors":[],"recs":[]}}'
    } | probe /dev/stdin | grep -F 'parsed=unavailable verified=unavailable first_unsupported=13 variant=inductive reason=3.1.0 record'
    probe tests/fixtures/identity.ndjson | grep -F 'first_unsupported=none verdict=accepted'
    if bash scripts/check-structures.sh --frontier tests/fixtures/identity.ndjson /bin/false; then
        echo 'unexpected checker exit treated as a frontier' >&2
        exit 1
    fi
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
"$bin/lean" -R tests/fixtures -o "$directory/Singletons.olean" tests/fixtures/Singletons.lean
LEAN_PATH="$directory" "$bin/leanexport" Singletons -- Token Witness Marker Joined > "$directory/singletons.ndjson"
cmp tests/fixtures/singletons.ndjson "$directory/singletons.ndjson"
PATH="$bin:$PATH" cargo test --locked --test cli singleton::singleton_reference -- --ignored --exact
if "$bin/lean" tests/fixtures/BadStructures.lean > "$directory/errors" 2>&1; then
    echo 'Lean accepted the invalid structures' >&2
    exit 1
fi
grep -E 'error: .*Hidden\.mk.*non positive occurrence' "$directory/errors"
grep -E 'error: Invalid universe level in constructor .*Small\.mk' "$directory/errors"
cargo test --locked --lib structures::
