set -euo pipefail
if [[ $# != 2 || -z $1 || -z $2 ]]; then
    echo 'usage: bash scripts/check-beta.sh CHECKER (ARCHIVE | --fixtures)' >&2
    exit 1
fi
binary=$1
archive=$2
checker=$(realpath "$(command -v leanchecker-paranoid)")
revision=$("${checker%/*}/lean" --githash)
if [[ $revision != 4b0b4e960f459d46bcc702df65fcda065cba602f ]]; then
    echo "Expected Lean v4.38.0-rc1, found revision $revision" >&2
    exit 1
fi
printf 'Lean v4.38.0-rc1 (%s)\n' "$revision"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

compare() {
    local file=$1 expected=$2 lean=0 fish=0
    "$checker" --from-export "$file" >"$work/lean" 2>&1 || lean=$?
    "$binary" <"$file" 2>"$work/fish" || fish=$?
    printf '%s: Lean %s, leanfish %s\n' "${file##*/}" "$lean" "$fish"
    [[ $lean == "$expected" ]]
    if [[ $expected == 1 ]]; then
        grep -Eq 'declaration type mismatch|type expected' "$work/lean"
    fi
    if [[ $fish == 2 && ${3:-} == tutorial ]]; then
        grep '^unsupported:' "$work/fish"
        return
    fi
    [[ $fish == "$expected" ]]
    if [[ $fish == 1 ]]; then
        grep '^invalid:' "$work/fish"
    else
        [[ ! -s $work/fish ]]
    fi
}

compare tests/fixtures/beta.ndjson 0
sed 's/"type":2/"type":1/g' tests/fixtures/beta.ndjson >"$work/capture.ndjson"
compare "$work/capture.ndjson" 1
cat tests/fixtures/{enumeration,beta-enumeration}.ndjson >"$work/on.ndjson"
compare "$work/on.ndjson" 0
sed 's/"fn":27,"arg":3/"fn":27,"arg":2/' "$work/on.ndjson" >"$work/off.ndjson"
compare "$work/off.ndjson" 1
if [[ $archive == --fixtures ]]; then
    exit 0
fi
for name in good/tutorial/{006_betaReduction,007_betaReduction2,008_forallSortWhnf} bad/tutorial/009_forallSortBad; do
    file="$work/${name##*/}.ndjson"
    tar -xOzf "$archive" "$name.ndjson" >"$file"
    expected=0
    if [[ $name == bad/* ]]; then expected=1; fi
    compare "$file" "$expected" tutorial
done
