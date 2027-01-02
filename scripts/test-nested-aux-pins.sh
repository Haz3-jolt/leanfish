set -euo pipefail
cd "$(dirname "$0")/.."
export expected_base expected_head
expected_base=$(git rev-parse HEAD^)
expected_head=$(git rev-parse HEAD)

git() {
    case "$*" in
        'rev-parse origin/main') echo "$expected_base" ;;
        'rev-parse origin/factory/lean-44') echo "${tracking_head-$expected_head}" ;;
        'ls-remote --refs origin refs/heads/main refs/heads/factory/lean-44')
            if [[ -n ${live_base-$expected_base} ]]; then
                printf '%s\trefs/heads/main\n' "${live_base-$expected_base}"
            fi
            if [[ -n ${live_head-$expected_head} ]]; then
                printf '%s\trefs/heads/factory/lean-44\n' "${live_head-$expected_head}"
            fi
            return "${remote_status-0}"
            ;;
        *) command git "$@" ;;
    esac
}
factory() {
    [[ $* == 'change status C-34' ]] || return 1
    printf '{"head_sha":"%s"}\n' "${reported_head-$expected_head}"
    return "${change_status-0}"
}
export -f git factory

check=(bash scripts/check-nested-aux-pair.sh --check-pins "$expected_base" "$expected_head")
"${check[@]}"
if live_base=$expected_head "${check[@]}" || live_head=$expected_base "${check[@]}" ||
    live_base='' "${check[@]}" || live_head='' "${check[@]}" ||
    tracking_head=$expected_base "${check[@]}" || reported_head=$expected_base "${check[@]}" ||
    reported_head='' "${check[@]}" || change_status=1 "${check[@]}" || remote_status=1 "${check[@]}"; then
    echo 'Accepted stale, missing or unconfirmed published pins' >&2
    exit 1
fi
status=0
result=$(live_base=$expected_head bash scripts/check-nested-aux-pair.sh \
    "$expected_base" "$expected_head" missing-archive 2>&1) || status=$?
[[ $status == 1 && $result == 'Stale LEAN-44 pair; refresh through Factory' ]]
