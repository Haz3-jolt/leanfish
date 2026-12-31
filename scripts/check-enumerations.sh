set -euo pipefail
cd "$(dirname "$0")/.."
cargo test --locked --lib enumeration
cargo build --locked --release
python3 scripts/check-enumerations.py "${CARGO_TARGET_DIR:-target}/release/leanfish" "$@"

# Anonymous constants resolve through checked definitions even in exports
# that also support enumeration eliminators.
if [[ ${1:-} != --fixtures ]]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    sed '/^{"thm"/d' tests/fixtures/identity.ndjson > "$work/anonymous.ndjson"
    cat >> "$work/anonymous.ndjson" <<'EOF'
{"def":{"all":[0],"hints":"opaque","levelParams":[],"name":0,"safety":"safe","type":4,"value":6}}
{"const":{"name":0,"us":[]},"ie":7}
{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":4,"value":7}}
EOF
    leanchecker --from-export "$work/anonymous.ndjson"
    "${CARGO_TARGET_DIR:-target}/release/leanfish" < "$work/anonymous.ndjson"
fi
