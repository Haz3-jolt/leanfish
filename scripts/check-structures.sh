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
    grep -F 'accepted_inductive_prefix=122' <<< "$frontier"
    grep -F 'first_unsupported=none verdict=accepted' <<< "$frontier"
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
"$bin/lean" -R tests/fixtures -o "$directory/GeneralStructures.olean" tests/fixtures/GeneralStructures.lean
cargo build --release --locked --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
cp tests/fixtures/nbox.ndjson "$directory/NBox.ndjson"
LEAN_PATH="$directory" "$bin/leanexport" Structures -- Parcel > "$directory/Parcel.ndjson"
for family in Mixer Couplet Collision Crate HAdd Prod Array; do
    LEAN_PATH="$directory" "$bin/leanexport" GeneralStructures -- "$family" > "$directory/$family.ndjson"
done
for family in NBox Parcel Mixer Couplet Collision Crate HAdd Prod Array; do
    stream="$directory/$family.ndjson"
    "$bin/leanchecker-paranoid" --from-export "$stream"
    "$binary" < "$stream"
done
LEAN_PATH="$directory" "$bin/leanexport" GeneralStructures -- Delayed > "$directory/converted.ndjson"
"$bin/leanchecker-paranoid" --from-export "$directory/converted.ndjson"
status=0
"$binary" < "$directory/converted.ndjson" 2> "$directory/errors" || status=$?
[[ $status == 2 ]]
grep -Fx 'unsupported: structure formation or field' "$directory/errors"
reject() {
    local reference=0 actual=0
    sed "$1" "${4:-$directory/Couplet.ndjson}" > "$directory/forged.ndjson"
    "$bin/leanchecker-paranoid" --from-export "$directory/forged.ndjson" > "$directory/errors" 2>&1 || reference=$?
    [[ $reference == 1 ]]
    grep -F "$2" "$directory/errors"
    "$binary" < "$directory/forged.ndjson" 2> "$directory/errors" || actual=$?
    [[ $actual == 1 ]]
    grep -Fx "invalid: $3" "$directory/errors"
}
for pair in NBox:u Parcel:u_1 Mixer:u_1 Couplet:u_1 Collision:u_2; do
    family=${pair%:*}
    stream="$directory/$family.ndjson"
    reject "s/\"str\":\"${pair#*:}\"/\"str\":\"freshTarget\"/" "Invalid recursor $family.rec" 'recursor universe' "$stream"
done
reject 's/"hasProjections":true/"hasProjections":false/' 'type cannot have eta with no projections' 'structure eta requires projections'
reject 's/"arg":9,"fn":8/"arg":7,"fn":8/' 'invalid occurrence of datatype' 'structure constructor result'
for edit in 's/"arg":16,"fn":35/"arg":5,"fn":35/' \
            's/"body":36,"name":8,"type":7/"body":36,"name":8,"type":5/' \
            's/"body":26,"name":8,"type":9/"body":26,"name":8,"type":5/'; do
    reject "$edit" 'Invalid recursor Couplet.rec' 'structure eliminator or rule'
done
STRUCTURE_EXPORTS="$directory" cargo test --locked --lib structures::general_groups -- --ignored --exact
cargo test --locked --lib structures::
