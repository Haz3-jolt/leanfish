set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ln -s "$PWD"/{Cargo.toml,Cargo.lock,src,tests,scripts} "$work/"
mkdir -p "$work/cargo target/release" "$work/target/release"
cp "${CARGO_TARGET_DIR:-target}/release/leanfish" "$work/cargo target/release/"
cd "$work"
export CARGO_TARGET_DIR="$PWD/cargo target"

expect_rejected() {
    local status=0
    bash scripts/check-release.sh "$1" || status=$?
    [[ $status == 1 ]]
}

bash scripts/check-release.sh target/release/leanfish
expect_rejected custom/release/leanfish
touch target/release/leanfish
expect_rejected target/release/leanfish
ln -sf missing target/release/leanfish
expect_rejected target/release/leanfish

mv "$CARGO_TARGET_DIR/release/leanfish" target/release/leanfish
touch "$CARGO_TARGET_DIR/release/leanfish"
bash scripts/check-release.sh target/release/leanfish
mv target/release/leanfish custom-leanfish
bash scripts/check-release.sh ./custom-leanfish
expect_rejected target/release/leanfish
rm "$CARGO_TARGET_DIR/release/leanfish"
expect_rejected target/release/leanfish
