set -euo pipefail
cd "$(dirname "$0")/.."
base=${1:?pass the full main SHA}
head=${2:?pass the full published C-39 SHA}
printf 'base=%s\nhead=%s\n' "$base" "$head"
[[ $base == "$(git rev-parse origin/main)" && $head == "$(git rev-parse HEAD)" ]] || {
    echo 'Expected origin/main and the checked-out C-39 revision' >&2
    exit 1
}
git merge-base --is-ancestor "$base" "$head" || {
    echo 'Refresh C-39 through the provider before replay' >&2
    exit 1
}
git diff --exit-code "$head" -- Cargo.toml Cargo.lock src examples scripts tests .github/workflows/ci.yml
git diff --exit-code "$base" "$head" -- Cargo.toml Cargo.lock src \
    .github/workflows/ci.yml scripts/check-indexed.sh scripts/kani-{env,lock}.sh \
    scripts/{setup-kani,test-kani-setup,test-kani-concurrency}.sh
gate=scripts/check-proof.sh
git show "$base:$gate" | sed '/^exit$/i\
for harness in eligible_positions nested_spines; do\
    timeout -k 10s 120s kani examples/nested/rules.rs --target-dir target/proof --harness "$harness" --exact --output-format terse\
done' | cmp - "$gate"
for harness in export::projection::parameter_selection_and_lift export::projection::two_field_projection \
               eligible_positions nested_spines; do
    grep -Fwq "$harness" "$gate" || { echo "Missing proof registration: $harness" >&2; exit 1; }
done
