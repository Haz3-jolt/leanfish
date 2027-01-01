set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p target
work=$(mktemp -d target/indexed.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
unset LEAN_SYSROOT
export LEAN_PATH="$work"
if lean --stdin <<< 'import Lean' >/dev/null 2>&1; then
    prefix=$(lean --print-prefix)
else
    pin=leanprover/lean4:v4.38.0-rc1
    if ! elan run "$pin" lean --stdin <<< 'import Lean' >/dev/null 2>&1; then
        if ! command -v elan >/dev/null; then
            (cd "$work" && apt-get download elan && dpkg-deb -x elan_*.deb .)
            export PATH="$PWD/$work/usr/bin:$PATH"
        fi
        export ELAN_HOME="$PWD/$work/elan"
        elan toolchain install "$pin"
    fi
    prefix=$(elan run "$pin" lean --print-prefix)
fi
export PATH="$prefix/bin:$PATH"
[[ $(lean --githash) == 4b0b4e960f459d46bcc702df65fcda065cba602f ]]
lean -R tests/fixtures -o "$work/Indexed.olean" tests/fixtures/Indexed.lean
leanexport Indexed -- compute Compass.follow HiddenAt > "$work/export.ndjson"
cmp tests/fixtures/indexed.ndjson "$work/export.ndjson"
lean -R tests/fixtures -o "$work/WeakIndexed.olean" tests/fixtures/WeakIndexed.lean
leanexport WeakIndexed -- SmallAt > "$work/weak.ndjson"
sed 's/"isImpredicative":false/"isImpredicative":true/;s/"isK":false/"isK":true/;s/"k":false/"k":true/' \
    "$work/weak.ndjson" > "$work/small-k.ndjson"
sed 's/"k":true/"k":false/' "$work/small-k.ndjson" > "$work/mismatched-k.ndjson"
errors=$work/errors
if lean tests/fixtures/BadIndexed.lean > "$errors" 2>&1; then
    echo 'Unexpected success for BadIndexed.lean' >&2
    exit 1
fi
[[ $(grep -c 'error:' "$errors") == 10 ]]
for message in '(kernel) application type mismatch' 'WrongIndex a A' \
    "(kernel) invalid occurrence of datatype 'WrongLevel'" \
    'impredicative types only eliminate to Prop' 'neither a K-like type or eta-expandable' \
    '(kernel) type is incorrectly marked as K-like: Its constructor has arguments' \
    'TraceAt a b' '@TraceAt.rec α a M seed M' 'M b h' 'TraceAt.rec seed ⋯ = other' 'Type 1'; do
    grep -F -- "$message" "$errors"
done
leanexport Init.Prelude -- Eq > "$work/eq.ndjson"
leanexport Indexed -- TraceAt > "$work/minimal.ndjson"
leanexport Indexed -- Compass.Bearing > "$work/ordinary.ndjson"
sed 's/"str":"u_1"/"str":"fresh"/' "$work/minimal.ndjson" > "$work/renamed-target.ndjson"
sed 's/"str":"u"/"str":"u_1"/' "$work/ordinary.ndjson" > "$work/unneeded-suffix.ndjson"
constructor_domains() {
    local carrier=$1 point=$2
    sed '$d' "$work/minimal.ndjson"
    cat <<EOF
{"il":3,"succ":1}
{"ie":42,"sort":3}
{"ie":43,"lam":{"binderInfo":"default","body":1,"name":3,"type":42}}
{"ie":44,"app":{"fn":43,"arg":0}}
{"ie":45,"lam":{"binderInfo":"default","body":1,"name":3,"type":0}}
{"ie":46,"app":{"fn":45,"arg":1}}
{"il":4,"max":[1,1]}
{"ie":47,"sort":4}
{"in":15,"str":{"pre":0,"str":"Carrier"}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2],"name":15,"safety":"safe","type":42,"value":0}}
{"ie":48,"const":{"name":15,"us":[1]}}
{"in":16,"str":{"pre":0,"str":"Again"}}
{"def":{"all":[16],"hints":{"regular":1},"levelParams":[2],"name":16,"safety":"safe","type":42,"value":48}}
{"ie":49,"const":{"name":16,"us":[1]}}
{"ie":50,"forallE":{"binderInfo":"implicit","body":10,"name":4,"type":$point}}
{"ie":51,"forallE":{"binderInfo":"implicit","body":50,"name":3,"type":$carrier}}
EOF
    tail -n 1 "$work/minimal.ndjson" | sed 's/"type":12}/"type":51}/'
}
constructor_domains 47 1 > "$work/ctor-max.ndjson"
constructor_domains 48 1 > "$work/ctor-alias.ndjson"
constructor_domains 49 1 > "$work/ctor-alias-chain.ndjson"
constructor_domains 42 1 > "$work/ctor-successor.ndjson"
constructor_domains 0 2 > "$work/ctor-unbound.ndjson"
sed '/^{"inductive"/i {"ie":52,"forallE":{"binderInfo":"implicit","body":36,"name":3,"type":47}}
     /^{"inductive"/s/"type":37}/"type":52}/' "$work/ctor-max.ndjson" > "$work/rec-max.ndjson"
sed '/^{"inductive"/i {"ie":52,"lam":{"binderInfo":"implicit","body":40,"name":3,"type":47}}
     /^{"inductive"/s/"rhs":41}/"rhs":52}/' "$work/ctor-max.ndjson" > "$work/rule-max.ndjson"
constructor_domains 44 1 > "$work/ctor-carrier-conversion.ndjson"
constructor_domains 0 46 > "$work/ctor-point-conversion.ndjson"
constructor_domains 3 1 > "$work/bad-ctor-carrier.ndjson"
constructor_domains 0 0 > "$work/bad-ctor-point.ndjson"
leanexport Indexed -- compute Compass.follow > "$work/calls.ndjson"
sed '/"ie":59/,$d' "$work/calls.ndjson" > "$work/conversion.ndjson"
cat >> "$work/conversion.ndjson" <<'EOF'
{"ie":59,"lam":{"binderInfo":"default","body":1,"name":4,"type":25}}
{"ie":60,"app":{"fn":59,"arg":13}}
{"ie":61,"app":{"fn":46,"arg":60}}
{"ie":62,"app":{"fn":58,"arg":61}}
{"ie":63,"lam":{"binderInfo":"default","body":62,"name":19,"type":24}}
{"ie":64,"lam":{"binderInfo":"default","body":63,"name":17,"type":44}}
{"ie":65,"lam":{"binderInfo":"default","body":64,"name":4,"type":1}}
{"ie":66,"lam":{"binderInfo":"implicit","body":65,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":66}}
EOF
sed '/"ie":60/,$d' "$work/calls.ndjson" > "$work/seed-conversion.ndjson"
cat >> "$work/seed-conversion.ndjson" <<'EOF'
{"ie":60,"lam":{"binderInfo":"default","body":1,"name":4,"type":13}}
{"ie":61,"app":{"fn":60,"arg":2}}
{"ie":62,"app":{"fn":1,"arg":61}}
{"ie":63,"app":{"fn":62,"arg":23}}
{"ie":64,"lam":{"binderInfo":"default","body":59,"name":19,"type":63}}
{"ie":65,"lam":{"binderInfo":"default","body":64,"name":17,"type":44}}
{"ie":66,"lam":{"binderInfo":"default","body":65,"name":4,"type":1}}
{"ie":67,"lam":{"binderInfo":"implicit","body":66,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":67}}
EOF
sed '/"ie":62/,$d' "$work/calls.ndjson" > "$work/point-conversion.ndjson"
cat >> "$work/point-conversion.ndjson" <<'EOF'
{"ie":62,"lam":{"binderInfo":"default","body":1,"name":3,"type":0}}
{"ie":63,"app":{"fn":62,"arg":1}}
{"ie":64,"lam":{"binderInfo":"default","body":61,"name":4,"type":63}}
{"ie":65,"lam":{"binderInfo":"implicit","body":64,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":65}}
EOF
sed '/"ie":53/,$d' "$work/calls.ndjson" > "$work/seed-carrier.ndjson"
cat >> "$work/seed-carrier.ndjson" <<'EOF'
{"ie":53,"const":{"name":10,"us":[3,3]}}
{"ie":54,"app":{"fn":53,"arg":48}}
{"ie":55,"app":{"fn":54,"arg":1}}
{"ie":56,"const":{"name":1,"us":[3]}}
{"ie":57,"app":{"fn":13,"arg":25}}
{"ie":58,"app":{"fn":21,"arg":26}}
{"ie":59,"app":{"fn":58,"arg":25}}
{"ie":60,"app":{"fn":57,"arg":59}}
{"ie":61,"app":{"fn":56,"arg":60}}
{"ie":62,"app":{"fn":61,"arg":2}}
{"ie":63,"app":{"fn":62,"arg":1}}
{"ie":64,"bvar":5}
{"ie":65,"app":{"fn":25,"arg":26}}
{"ie":66,"app":{"fn":21,"arg":64}}
{"ie":67,"app":{"fn":66,"arg":26}}
{"ie":68,"app":{"fn":65,"arg":67}}
{"ie":69,"lam":{"binderInfo":"default","body":68,"name":13,"type":63}}
{"ie":70,"lam":{"binderInfo":"default","body":69,"name":18,"type":48}}
{"ie":71,"app":{"fn":55,"arg":70}}
{"ie":72,"app":{"fn":71,"arg":1}}
{"ie":73,"app":{"fn":72,"arg":1}}
{"ie":74,"const":{"name":9,"us":[3]}}
{"ie":75,"app":{"fn":74,"arg":48}}
{"ie":76,"app":{"fn":75,"arg":1}}
{"ie":77,"app":{"fn":73,"arg":76}}
{"ie":78,"lam":{"binderInfo":"default","body":77,"name":19,"type":24}}
{"ie":79,"lam":{"binderInfo":"default","body":78,"name":17,"type":44}}
{"ie":80,"lam":{"binderInfo":"default","body":79,"name":4,"type":1}}
{"ie":81,"lam":{"binderInfo":"implicit","body":80,"name":3,"type":0}}
{"def":{"all":[15],"hints":{"regular":1},"levelParams":[2,16],"name":15,"safety":"safe","type":52,"value":81}}
EOF
sed '/"ie":53}/s/"us":\[3,1\]/"us":[1,3]/' "$work/calls.ndjson" > "$work/swapped-universes.ndjson"
sed '/"ie":62,/s/"body":61,"name":4,"type":1/"body":61,"name":4,"type":0/' "$work/calls.ndjson" > "$work/bad-point.ndjson"
sed 's/"arg":13,"fn":57/"arg":2,"fn":57/' "$work/calls.ndjson" > "$work/index.ndjson"
sed 's/"body":1,"name":14/"body":2,"name":14/' "$work/minimal.ndjson" > "$work/rule.ndjson"
sed 's/"arg":1,"fn":9}/"arg":2,"fn":9}/' "$work/minimal.ndjson" > "$work/constructor.ndjson"
sed 's/"isK":true/"isK":false/;s/"k":true/"k":false/' "$work/minimal.ndjson" > "$work/large.ndjson"
binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
compare() {
    local input=$work/$1.ndjson lean_code=0 fish_code=0
    leanchecker --from-export "$input" || lean_code=$?
    env -i PATH='' "$binary" < "$input" > "$work/stdout" 2> "$work/stderr" || fish_code=$?
    echo "$1: Lean $lean_code, leanfish $fish_code"
    [[ $lean_code == "$2" && $fish_code == "$3" && ! -s $work/stdout ]]
    case $fish_code in
        0) [[ ! -s $work/stderr ]] ;;
        1) grep -q '^invalid:' "$work/stderr" ;;
        2) grep -q '^unsupported:' "$work/stderr" ;;
    esac
}
for input in eq minimal ordinary calls ctor-max ctor-alias ctor-alias-chain; do
    compare "$input" 0 0
done
for input in renamed-target unneeded-suffix index rule constructor large swapped-universes bad-point \
    bad-ctor-carrier bad-ctor-point ctor-successor ctor-unbound rec-max rule-max; do
    compare "$input" 1 1
done
compare ctor-carrier-conversion 0 2
compare ctor-point-conversion 0 2
compare weak 0 0
compare small-k 0 0
compare mismatched-k 1 1
compare conversion 0 2
compare seed-conversion 0 2
compare point-conversion 0 2
compare seed-carrier 0 2
compare export 0 0
LEANFISH_TEST_BIN="$binary" cargo test --locked --test cli indexed::
