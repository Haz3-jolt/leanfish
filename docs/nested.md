# Nested occurrences (LEAN-41)

`examples/nested` is a **prerequisite probe**, not a declaration checker.
It reads a bounded 3.2.0 export containing a container followed by one
family. Success describes one field in that stream. It does not install
either group, authorize reduction or affect `leanfish`.

## Checked fragment

* Reuse the [direct probe](recursive.md)'s strict record and backward
  reference tables, direct field classifier and `check::group`. Limit input
  to 1 MiB **before** UTF-8 decoding: oversized streams decline even if the
  extra byte starts a multibyte character. In-bound invalid UTF-8 is malformed.
  Allow one member per group, at most two parameters, eight constructors
  and eight fields per constructor. Read the type telescope, then check the
  parameter prefix, field count and fully applied result of **every**
  constructor. Check ownership, order and distinct names. Counts and flags
  cannot establish positivity.
* For positive evidence the prior group must pass the direct probe, including
  its derived recursor type and rules. This limits it to recursive sums with
  at least two constructors and one or two type parameters in `Type` or
  `Type u`. Its fields are parameter elements or uniform direct recursive
  applications. `Box (Box α)` in place of `Box α` violates uniformity even
  if `numParams` is one. Intersect eligible positions across constructors.
  A function field `α → β` removes the domain position: substituting `Bad`
  there would put `Bad` in a function domain. Such arrows and mixed/Prop
  sorts are analyzed for diagnostics only; without a checked prior group
  **no** position can produce evidence.
* The second group has no indices and exactly one nested field. Other fields
  must be direct. For success its parameters and result share `Type` or
  `Type v`. Match the earlier container's identity and universe arity;
  instantiate its one level at zero, the current level variable or closed
  one. Compare both the parameter and result sorts to the recursive family
  sort. In particular `Prop → Type` cannot nest a proposition and a Prop
  container cannot nest a Type family. No cumulativity or reduction is
  assumed. Unknown levels and unsupported sort expressions decline.
* Strip exactly the container arity. Exactly one argument must be the
  current family with its declared levels and all parameters in order.
  For `p` parameters after `k` fields these are de Bruijn indices
  `k+p-1, …, k`. Other container arguments must be in-scope type parameters.
  Direct or nested recursion in a function domain fails. Unknown heads,
  general products, more nesting, dependent arguments and larger shapes
  decline, rather than being treated as positive.

The private container analysis keeps the checked direct family separately
from diagnostic information. `NestedOccurrence` reports the container and
family name/level IDs, parameter position (zero based), family arity,
constructor, depth and recursive expression ID. Its ordered arguments use
`Parameter(slot)` in origin order or `Recursive` for the family applied to
all parameters; there are no residual indices. These IDs are local to the
input; the report is not a transferable capability. The current group's
recursors and ancillary flags are **not** verified. LEAN-44 still needs
scoped auxiliary families and checked recursors, including rule bodies,
before any registration. Production checks the direct `Chain` group and
declines `Tree` at `unsupported: nested inductive recursors`.

## Lean and Rust controls

With the [fixture toolchain](../tests/fixtures/README.md) on `PATH`
(Lean 4.38.0-rc1, `leanexport`, `leanchecker`) and Rust 1.100.0:

```bash
bash scripts/check-nested.sh
cargo test --locked --test nested
bash scripts/test-kani-setup.sh
```

The script regenerates and compares `tests/fixtures/nested.ndjson` (unedited
`leanexport Nested -- Tree` stdout) and separately exports `Grove`. Both
elaborate and pass `leanchecker --from-export`. The locked release probe
finds `Chain (Tree α β)` at position 0 after one preceding field, and
`Pairs α (Grove α)` at position 1 with a polymorphic universe. The
production library and locked release stdin binary decline the first export
at the nested recursor guard. The prefix counter credits only `Chain`, its
two constructors and its recursor, not `Tree` or its auxiliaries.

`BadNested.lean` produces two elaborator parameter mismatches (`Twisted`
and `Swapped`), a kernel non-positive occurrence (`Contra`), and two
kernel universe mismatches (`Holds` and `Raise`). These failures do not
produce Lean exports. `tests/nested.rs` uses **synthetic** mutations of the
positive export to isolate those checks. It also varies names, binder
depth, missing/replaced/captured arguments, direct and nested domains,
recursor evidence, instantiated levels and unresolved prerequisites. The
probe's diagnostics are about this fragment, not verdicts on whole inputs.

## Implementation proofs

Kani 0.69.0 checks the functions used by the probe in
`examples/nested/rules.rs`:

* `eligible_positions` compares the per-constructor bit mask to two
  independent Boolean positions over zero to eight symbolic field uses and
  one or two parameters. Unknown/nonuniform uses cannot produce a mask;
  domain uses remove the corresponding position. Three covers reached.
* `nested_spines` runs `occurrence` with arbitrary instantiated sorts, mask
  and prior-check status, zero to two family parameters, zero to seven
  prior fields and one or two arguments rooted at distinct entries of a
  symbolic six-node head table (out-of-range edges map to `Other`). Success
  implies checked status, a permitted position, matching non-Prop sorts,
  an explicit uniform spine and the right origin slot for any other argument.
  Covers reach a shifted two-parameter success and negative, Prop and
  universe failures. All four reached.

The direct classifier also has its own bounded proof. These are not proofs
of decoding, extracting heads/uses, instantiation, walking all constructors,
the full prior checker, or positivity in general. The proofs assume faithful
translation to the bounded representations. Both the probe and the Kani
harness import the same `src/export/recursive/field.rs` as production.
`scripts/check-proof.sh` retains all baseline harnesses, including the
[direct recursion checks](recursive.md), before the two nested harnesses.

## Frozen replay

Run from the repo root with the same pinned Lean tools and an up-to-date
`origin/main`. Set `OLD_BIN` to Lean 4.37.1's `bin` directory for the two
3.1 inputs. Set `BASE_SHA` and `HEAD_SHA` to the **full** main and C-39
commit IDs supplied to the independent runner. Before measuring, require
the actual pair, baseline ancestry, unchanged production and Kani setup,
and the complete baseline proof script as a prefix of the combined gate.
The preflight also checks for both projection and both nested harness names;
it does **not** replace running `bash scripts/test-kani-setup.sh`. Keep its
SHA output with the per-input log. Build the baseline separately from that commit.

```bash
set -euo pipefail
mkdir -p target
bash scripts/check-nested-integration.sh "$BASE_SHA" "$HEAD_SHA" | tee target/nested-pair.log
base=$(mktemp -d target/nested-base.XXXXXXXX)
trap 'rm -rf "$base"' EXIT
git archive "$BASE_SHA" Cargo.toml Cargo.lock src | tar -x -C "$base"
cargo build --release --locked --bin leanfish --manifest-path "$base/Cargo.toml" --target-dir "$base/build"
BASE_BIN="$base/build/release/leanfish"
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
cargo build --release --locked --bin leanfish --example nested
release="${CARGO_TARGET_DIR:-target}/release"
HEAD_BIN="$release/leanfish"
bash scripts/check-export31.sh "$OLD_BIN" "$(lean --print-prefix)/bin"
for name in pi-closure-context closure-level-subst; do
    file="$base/$name.ndjson"
    tar -xOf "$ARCHIVE" "bad/bugs/$name.ndjson" >"$file"
    status=0; "$OLD_BIN/leanchecker" --from-export "$file" || status=$?; test "$status" = 1
    for binary in "$BASE_BIN" "$HEAD_BIN"; do
        sed '/"const"/,$d' "$file" | "$binary"
        status=0; "$binary" <"$file" 2>"$base/reason" || status=$?
        test "$status" = 2
        grep -Fx 'unsupported: 3.1.0 constant' "$base/reason"
    done
done
bash scripts/check-wide.sh "$ARCHIVE"
for name in good/perf/level-max-imax good/tutorial/029_defEqLambda \
            good/tutorial/044_natDef bad/tutorial/116_reflOccLeft bad/tutorial/117_reflOccInIndex \
            bad/bugs/open-term-cache-context; do
    file="$base/${name##*/}.ndjson"
    tar -xOf "$ARCHIVE" "$name.ndjson" >"$file"
    expected=0; if [[ $name == bad/* ]]; then expected=1; fi
    status=0; leanchecker --from-export "$file" || status=$?; test "$status" = "$expected"
    for binary in "$BASE_BIN" "$HEAD_BIN"; do
        status=0; "$binary" <"$file" || status=$?; test "$status" = "$expected"
    done
done
for name in bugs/nested-in-nonuniform bugs/nested-negative \
            bugs/nested-in-prop-container other/nested-container-universe; do
    file="target/${name#*/}.ndjson"
    tar -xOf "$ARCHIVE" "bad/$name.ndjson" >"$file"
    echo "$name"
    status=0; leanchecker --from-export "$file" || status=$?; test "$status" = 1
    for binary in "$BASE_BIN" "$HEAD_BIN"; do
        status=0; "$binary" <"$file" 2>"$base/reason" || status=$?; test "$status" = 2
        if [[ $name == bugs/nested-negative ]]; then
            sed -n '1,/^{"inductive"/p' "$file" | "$binary"
            grep -Fx 'unsupported: structure shape' "$base/reason"
        fi
        cat "$base/reason"
    done
    status=0; "$release/examples/nested" <"$file" || status=$?; echo "probe: $status"
done
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN" --counts >>target/nested-pair.log
tail -9 target/nested-pair.log
diff -u <(awk -F '\t' '$2=="base" {print $1,$3,$4}' target/nested-pair.log) \
        <(awk -F '\t' '$2=="head" {print $1,$3,$4}' target/nested-pair.log)
for name in pi-closure-context closure-level-subst; do
    for side in base head; do
        grep -Fx "bad/bugs/$name.ndjson"$'\t'"$side"$'\tunsupported: 3.1.0 constant\t1' target/nested-pair.log
    done
done
```

`--counts` adds tab-separated input, side, whole-stream outcome and number
of checked declarations. It replays the original bytes through each `def`,
`thm` or `inductive` until the first unsuccessful prefix. A successful group
counts its types, constructors and recursors together. Only a successful
**whole** stream contributes to `completed` and `declarations`. These counts
are per input, not deduplicated names. For a separate raw Mathlib stream,
the runner can use `checked_declarations(binary, lines)` from the same
script with a binary line iterator, alongside its independent whole-input
run. The public archive does not include Mathlib.

All four raw files: Lean rejects (1); both production binaries return
`unsupported` (2) **before** nested validation. In `nested-negative`, the
empty enumeration `False` checks before the checker declines `Fn`.

| Case | Lean kernel reason | Production first blocker | Isolated probe only |
| --- | --- | --- | --- |
| `nested-in-nonuniform` | `Box` parameters/levels | `Box`: structure elimination mode | nonuniform container parameter |
| `nested-negative` | negative domain in auxiliary `Fn` | `Fn`: structure shape | declines earlier empty group |
| `nested-in-prop-container` | mutual universe mismatch | `Nonempty`: structure elimination mode | declines `Sort u` parameter |
| `nested-container-universe` | mutual universe mismatch | `Lift`: structure formation or field | container universe mismatch |

## Provider refresh (R-968, local only)

P-6071 observed equal decisions on `2a9d164348c8`, but that revision lacked
the projection decoder changes and both projection proofs (F-656). The
provider merged main `26a35317856e6a6635420729cc6333c6354a6dc6` into C-39
as `586c29bc23830c90e9f6096187f489066048f783`. The preflight rejects the
old head and old baseline pins and passes on this pair. The separately
built locked release binaries are byte-identical. On the provider merge,
`bash scripts/test-kani-setup.sh` verified all 38 distinct harnesses with
Kani 0.69.0 (108/108 covers), including the two projection and two nested
proofs. This was proof execution, not just the concurrency dispatch test.

Both sides of the local cb9adefe replay completed 43/258 valid inputs
with **78 checked declarations**, rejected 57/235 invalid inputs (29 invalid,
28 malformed) and declined 393 inputs. No per-input verdict, decline reason
or declaration count changed. There were no wrong or lost decisions or
execution errors. The 1,566 declarations in declined prefixes and 33 in
rejected prefixes are separate from the 78. **Zero completed-input or
fully checked declaration gains.** Lean rejected all four nested controls;
both binaries still declined at the earlier blockers in the table.

The local pair excludes full Mathlib and nine large valid inputs. It does
not certify the subsequent published snapshot. Per P-6311 the independent
runner must repeat the preflight and pair on that exact SHA and include full
Mathlib. Attach both SHAs, omissions, per-input changes and counts for each
side; mark unavailable counts as unmeasured, not zero. AC-13–15 remain on
hold pending zero wrong or lost decisions or execution errors, combined
proofs, Lean controls, CI and independent review on that revision.

## Historical integration report (R-768)

P-4180 reported 24 lost decisions for a stale head against `f95da56c`.
The local comparison here is between the pinned baseline
`dfda29fef86cda9d0dbb0bf8c4755e3fc09623de` and its merge into
`325a3f530d2f0352ec93ce37abc2e942bebf1087`. Production and Kani setup
match the baseline; the separately built locked release binaries compare
byte-for-byte equal. The two 3.1 prefixes through `FalseTy` check, then
`const` at `ie:3` blocks the full input. Neither is a new decision.

| Input | Lean | Main and merge |
| --- | --- | --- |
| `bugs/pi-closure-context` | rejects `bad` | `unsupported: 3.1.0 constant` |
| `bugs/closure-level-subst` | rejects `lower` | `unsupported: 3.1.0 constant` |
| `tutorial/044_natDef` | accepts | accepts |
| `tutorial/116_reflOccLeft` | rejects negative occurrence | `malformed: inconsistent recursor parameters` |
| `tutorial/117_reflOccInIndex` | rejects invalid occurrence | `malformed: inconsistent recursor parameters` |
| `perf/level-max-imax` | accepts | accepts |
| `bugs/open-term-cache-context` | application type mismatch at `f y` | `invalid: product type mismatch` |
| `tutorial/029_defEqLambda` | accepts | accepts |

Lean and the merged release also reject the first `imax` → `max` mutation
of `level-max-imax` with a definition type mismatch.

All 493 public inputs had identical outcomes and counts: 33/258 valid
accepted, 44/235 invalid rejected (21 invalid, 23 malformed), 416 declined,
zero wrong or lost decisions, crashes, timeouts or other errors. Each side
completed 33 valid streams with 40 checked declarations. Of 303 checked
declarations across all prefixes, 248 were in declined streams and 15 in
rejected streams. These partial checks are not completed inputs.
**Zero additional fully checked declarations or completed inputs.**

This historical run also excluded full Mathlib and the nine large valid
inputs. If main moves, refresh and repeat rather than carrying results forward.
