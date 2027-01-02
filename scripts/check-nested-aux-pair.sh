set -euo pipefail
base=${1:?usage: bash scripts/check-nested-aux-pair.sh BASE_SHA HEAD_SHA ARENA_ARCHIVE}
head=${2:?missing head SHA}
archive=${3:?missing Arena archive}

[[ $base =~ ^[0-9a-f]{40}$ && $head =~ ^[0-9a-f]{40}$ && $base != "$head" ]] || {
    echo 'Expected two distinct full commit SHAs' >&2
    exit 1
}
git merge-base --is-ancestor "$base" "$head" || {
    echo "Not an integrated pair: $base is not an ancestor of $head" >&2
    exit 1
}
check_pins() {
    [[ $(git rev-parse origin/main) == "$base" && $(git rev-parse HEAD) == "$head" ]] || {
        echo 'Pinned pair differs from origin/main and the checked-out head' >&2
        exit 1
    }
}
check_pins
git diff --exit-code "$base" "$head" -- Cargo.toml Cargo.lock src .github/workflows/ci.yml \
    scripts/test-{application-and-substitution,complete-signature,kani-setup}.sh

mkdir -p target
work=$(mktemp -d target/nested-aux.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
tar -xzf "$archive" -C "$work" bad/bugs/open-term-cache-context.ndjson \
    good/tutorial/029_defEqLambda.ndjson good/perf/level-max-imax.ndjson
for revision in "$base" "$head"; do
    echo "Checking $revision"
    dir="$work/$revision"
    mkdir "$dir"
    git archive "$revision" | tar -xf - -C "$dir"
    cargo build --locked --release --manifest-path "$dir/Cargo.toml" --target-dir "$dir/target"
    bin="$dir/target/release/leanfish"
    status=0
    timeout 30 "$bin" < "$work/bad/bugs/open-term-cache-context.ndjson" 2> "$work/cache.err" || status=$?
    [[ $status == 1 ]]
    grep -q '^invalid:' "$work/cache.err"
    echo 'bugs/open-term-cache-context: invalid'
    for control in tutorial/029_defEqLambda perf/level-max-imax; do
        timeout 30 "$bin" < "$work/good/$control.ndjson"
        echo "$control: accepted"
    done
done
python3 "$work/$head/scripts/check-arena.py" "$archive" \
    "$work/$base/target/release/leanfish" "$work/$head/target/release/leanfish"
check_pins
