set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/kani-lock.sh
source scripts/kani-env.sh
ulimit -v 4194304
result=$(mktemp)
trap 'rm -f "$result"' EXIT

timeout -k 10s 120s kani src/context.rs --target-dir target/proof \
    --harness application_and_substitution --exact --output-format terse | tee "$result"
grep -Eq '^ +\*\* 0 of [1-9][0-9]* failed' "$result"
grep -Fxq 'VERIFICATION:- SUCCESSFUL' "$result"
grep -Fq '** 6 of 6 cover properties satisfied' "$result"
