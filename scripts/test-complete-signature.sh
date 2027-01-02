set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/kani-lock.sh
source scripts/kani-env.sh
ulimit -v 4194304
result=$(mktemp)
trap 'rm -f "$result"' EXIT

for run in 1 2 3; do
    echo "complete_signature run $run/3"
    timeout -k 10s 120s cargo kani --lib --target-dir target/proof \
        --harness kernel::definition::complete_signature --exact --output-format terse | tee "$result"
    grep -Fxq 'VERIFICATION:- SUCCESSFUL' "$result"
    grep -Fq '3 of 3 cover properties satisfied' "$result"
done
