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
cargo build --locked --release --bin leanfish
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
export LEAN_PATH="$directory"
for module in GeneralStructures Combined; do
    "$bin/lean" -R tests/fixtures -o "$directory/$module.olean" "tests/fixtures/$module.lean"
done
for family in Mixer Couplet Collision Crate HAdd Prod Array; do
    "$bin/leanexport" GeneralStructures -- "$family" > "$directory/$family.ndjson"
done
"$bin/leanexport" Combined -- Duo Route Stem Twigs Evidence Choice Bundle True And Exists Acc Walk Passage > "$directory/groups.ndjson"
"$bin/leanexport" Combined -- selection > "$directory/selection.ndjson"
"$bin/leanchecker" --from-export "$directory/selection.ndjson"
sed '/"ie":86}/s/"body":13/"body":25/' "$directory/selection.ndjson" > "$directory/wrong-return.ndjson"
status=0
"$bin/leanchecker" --from-export "$directory/wrong-return.ndjson" > "$directory/errors" 2>&1 || status=$?
[[ $status == 1 ]]
grep -F "declaration type mismatch, 'choose'" "$directory/errors"
sed 's/Duo/TwoParts/g; s/Route/Connection/g; s/Twigs/Children/g; s/Passage/Bridge/g' "$directory/groups.ndjson" > "$directory/renamed.ndjson"
sed 's/"str":"outParam"/"str":"semiOutParam"/' "$directory/HAdd.ndjson" > "$directory/annotation.ndjson"
for family in Mixer Couplet Collision Crate HAdd Prod Array groups renamed annotation; do
    stream="$directory/$family.ndjson"
    "$bin/leanchecker" --from-export "$stream"
    env -i PATH='' "$binary" < "$stream"
done
reject() {
    local reference=0 actual=0
    sed "$1" "$directory/${3:-groups}.ndjson" > "$directory/forged.ndjson"
    "$bin/leanchecker" --from-export "$directory/forged.ndjson" > "$directory/errors" 2>&1 || reference=$?
    [[ $reference == 1 ]]
    grep -F "$2" "$directory/errors"
    env -i PATH='' "$binary" < "$directory/forged.ndjson" > "$directory/stdout" 2> "$directory/errors" || actual=$?
    [[ $actual == 1 && ! -s $directory/stdout ]]
    grep -F 'invalid:' "$directory/errors"
}
reject 's/"body":10,"name":8,"type":5/"body":10,"name":8,"type":9/' 'Invalid recursor Duo.rec'
reject 's/"arg":9,"fn":8/"arg":7,"fn":8/' 'invalid occurrence of datatype'
reject 's/"arg":9,"fn":60/"arg":21,"fn":60/' 'Invalid recursor Route.rec'
reject 's/"name":44,"us":\[6,1\]/"name":54,"us":[6,1]/' 'Invalid recursor Twigs.rec'
reject 's/"rhs":746/"rhs":716/' 'Invalid recursor Passage.rec'
reject 's/"hasProjections":true/"hasProjections":false/' 'type cannot have eta with no projections'
reject 's/"name":8,"type":7/"name":8,"type":8/g' 'Invalid recursor HAdd.rec' HAdd
reject 's/"str":"outParam"/"str":"otherIdentity"/' 'Invalid recursor HAdd.rec' HAdd
reject 's/"str":"u_2"/"str":"freshTarget"/' 'Invalid recursor Collision.rec' Collision
STRUCTURE_EXPORTS="$directory" cargo test --locked --lib structures::general_groups -- --ignored --exact
cargo test --locked --lib structures::
