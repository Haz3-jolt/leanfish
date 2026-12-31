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
before any registration. Production still stops on unsupported constants
and independently declines nested recursors in the structural checker.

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
production library and locked release stdin binary decline the first export.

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
translation to the bounded representations. R-562's local
`bash scripts/test-kani-setup.sh` passed the concurrency check and all
22 harnesses (65/65 covers), including both [3.1 profile harnesses](export31.md),
`wide_parameter_rules`, the five [product harnesses](products.md) and both
nested harnesses.

## Frozen replay

Run from the repo root with the same pinned Lean tools and an up-to-date
`origin/main`. Set `OLD_BIN` to Lean 4.37.1's `bin` directory for the two
3.1 inputs. Set `BASE_SHA` and `HEAD_SHA` to the **full** main and C-39
commit IDs supplied to the independent runner. Before measuring, require
the actual pair, baseline ancestry, unchanged production and Kani setup,
and the complete baseline proof script as a prefix of the combined gate.
Build the baseline separately from that commit.

```bash
set -euo pipefail
test "$BASE_SHA" = "$(git rev-parse origin/main)"
test "$HEAD_SHA" = "$(git rev-parse HEAD)"
git rev-parse "$BASE_SHA" "$HEAD_SHA"
git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA"
git diff --exit-code "$BASE_SHA" -- Cargo.toml Cargo.lock src scripts/kani-{env,lock}.sh \
    scripts/{setup-kani,test-kani-setup,test-kani-concurrency}.sh
git show "$BASE_SHA:scripts/check-proof.sh" | \
    cmp -n "$(git cat-file -s "$BASE_SHA:scripts/check-proof.sh")" - scripts/check-proof.sh
mkdir -p target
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
        grep -Fx 'unsupported: expression' "$base/reason"
    done
done
bash scripts/check-wide.sh "$ARCHIVE"
for name in good/perf/level-max-imax good/tutorial/029_defEqLambda \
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
    status=0; "$HEAD_BIN" <"$file" || status=$?; test "$status" = 2
    status=0; "$release/examples/nested" <"$file" || status=$?; echo "probe: $status"
done
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN" --counts >target/nested-pair.log
tail -9 target/nested-pair.log
diff -u <(awk -F '\t' '$2=="base" {print $1,$3,$4}' target/nested-pair.log) \
        <(awk -F '\t' '$2=="head" {print $1,$3,$4}' target/nested-pair.log)
for name in pi-closure-context closure-level-subst; do
    for side in base head; do
        grep -Fx "bad/bugs/$name.ndjson"$'\t'"$side"$'\tunsupported: expression\t1' target/nested-pair.log
    done
done
```

`--counts` adds tab-separated input, side, whole-stream outcome and number
of accepted `def`/`thm` prefixes. It replays the original bytes through
each declaration until the first unsuccessful prefix. Only a successful
**whole** stream contributes to `completed` and `declarations`. These counts
are per input, not deduplicated names. For a separate raw Mathlib stream,
the runner can use `checked_declarations(binary, lines)` from the same
script with a binary line iterator, alongside its independent whole-input
run. The public archive does not include Mathlib.

All four raw files: Lean rejects (1); production returns `unsupported:
expression` (2) on the first `const`, **before** nested validation.

| Case | Lean kernel reason | First constant `ie` | Isolated probe only |
| --- | --- | ---: | --- |
| `nested-in-nonuniform` | `Box` parameters/levels | 1 | nonuniform container parameter |
| `nested-negative` | negative domain in auxiliary `Fn` | 1 | declines earlier empty group |
| `nested-in-prop-container` | mutual universe mismatch | 4 | declines `Sort u` parameter |
| `nested-container-universe` | mutual universe mismatch | 4 | container universe mismatch |

## Integration report (R-562)

Independent report P-3157 compared main `3357e9e31cf776a44a87d69b80680e2bfba63657`
with `2525db25bc23b33ed6f0edfe51373816644d8d18`. Both had 50 correct
decisions and 443 declines. Full Mathlib declined at expression handling;
nine other large valid inputs were omitted. That head lacked LEAN-51's
proof lock and concurrency test. P-3157 did not report declaration counts.

Local replay compared the same main with the **provider merge**
`d51fdb98eeb89db33579fbe18ed8cd19f0995558`. Main is its second parent.
Production and Kani setup match main; `check-proof.sh` only appends the two
nested harnesses. No per-input outcomes or first blockers changed. Both 3.1
prefixes through `FalseTy` check, then `const` at `ie:3` blocks the full input.
Neither is a new decision.

| Input | Lean | Main and merge |
| --- | --- | --- |
| `bugs/pi-closure-context` | rejects `bad` | `unsupported: expression` |
| `bugs/closure-level-subst` | rejects `lower` | `unsupported: expression` |
| `perf/level-max-imax` | accepts | accepts |
| `bugs/open-term-cache-context` | application type mismatch at `f y` | `invalid: product type mismatch` |
| `tutorial/029_defEqLambda` | accepts | accepts |

Lean and the merged release also reject the first `imax` → `max` mutation
of `level-max-imax` with a definition type mismatch.

All 493 public inputs had identical outcomes and checked prefix counts on main and
the merge: 30/258 valid accepted, 20/235 invalid rejected (16 invalid,
4 malformed), 443 declined (441 expression, one axiom, one product requiring
conversion), zero wrong or lost decisions, crashes, timeouts or other errors.
Each side completed 30 valid streams with 30 checked definitions. Separately,
replaying prefixes ending at each `def` or `thm` until the first failure
found 34 successful declaration prefixes in declined streams and one in a
rejected stream on each side. These are not completed inputs.
**Zero additional fully checked declarations or completed inputs.**

This local run excluded full Mathlib and the nine large valid inputs. Per
P-3159 and P-3243, AC-13/15 remain on hold for independent cb9adefe and full
Mathlib results on the **published post-R-562 C-39 snapshot**, not the provider merge.
Record both SHAs, omissions, checked declarations and completed inputs on
each side, per-input decisions and reason changes including both 3.1 cases.
Require zero wrong or lost decisions or errors, passing CI with all proof
gates and independent review. If main moves, refresh and repeat.
