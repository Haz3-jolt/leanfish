set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/kani-lock.sh

cpu=$(awk '/^Cpus_allowed_list:/ { split($2, cpus, /[-,]/); print cpus[1] }' /proc/self/status)
taskset -pc "$cpu" "$$"
workers=()
trap 'kill "${workers[@]}" 2>/dev/null || true; wait' EXIT
for worker in 1 2; do
    yes >/dev/null &
    workers+=("$!")
done

for run in 1 2 3; do
    echo "Standalone application under contention: $run/3"
    time bash scripts/test-application-and-substitution.sh
    kill -0 "${workers[@]}"
done
