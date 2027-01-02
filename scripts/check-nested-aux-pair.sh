set -euo pipefail
mode=published
if [[ ${1:-} == --check-pins || ${1:-} == --local ]]; then
    mode=$1
    shift
fi
if [[ $mode == --check-pins && $# != 2 || $mode != --check-pins && $# != 3 ]]; then
    echo 'Expected [--local] BASE_SHA HEAD_SHA ARENA_ARCHIVE or --check-pins BASE_SHA HEAD_SHA' >&2
    exit 1
fi
base=$1
head=$2

[[ $base =~ ^[0-9a-f]{40}$ && $head =~ ^[0-9a-f]{40}$ && $base != "$head" ]] || {
    echo 'Expected two distinct full commit SHAs' >&2
    exit 1
}
git merge-base --is-ancestor "$base" "$head" || {
    echo "Not an integrated pair: $base is not an ancestor of $head" >&2
    exit 1
}
check_pins() {
    local tips change change_head
    [[ $(git rev-parse origin/main) == "$base" && $(git rev-parse HEAD) == "$head" ]] || {
        echo 'Pinned pair differs from origin/main and the checked-out head' >&2
        exit 1
    }
    if [[ $mode == --local ]]; then
        echo 'Local replay only; published pins not checked' >&2
        return
    fi
    change=$(factory change status C-34)
    change_head=$(jq -er '.head_sha' <<< "$change")
    if [[ $(git rev-parse origin/factory/lean-44) != "$head" || $change_head != "$head" ]]; then
        echo 'Unpublished LEAN-44 head; refresh through Factory' >&2
        exit 1
    fi
    tips=$(git ls-remote --refs origin refs/heads/main refs/heads/factory/lean-44)
    if ! grep -Fxq "$base"$'\trefs/heads/main' <<< "$tips" ||
        ! grep -Fxq "$head"$'\trefs/heads/factory/lean-44' <<< "$tips"; then
        echo 'Stale LEAN-44 pair; refresh through Factory' >&2
        exit 1
    fi
}
check_pins
if [[ $mode == --check-pins ]]; then
    exit 0
fi
archive=${3:?missing Arena archive}
git diff --exit-code "$base" "$head" -- Cargo.toml Cargo.lock src .github/workflows/ci.yml \
    scripts/test-{application-and-substitution,application-load,application-partitions,complete-signature,kani-setup}.sh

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
