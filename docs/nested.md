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
translation to the bounded representations. R-411's local Kani gate passed
all 19 harnesses (58/58 covers), including the five [product harnesses](products.md)
and both nested harnesses.

## Frozen replay

Run from the repo root with the same pinned Lean tools and an up-to-date
`origin/main`. Require that the candidate contains the measured baseline
and has no production changes. Build the baseline separately from that commit.

```bash
set -euo pipefail
BASE_SHA=$(git rev-parse origin/main)
git rev-parse HEAD "$BASE_SHA"
git merge-base --is-ancestor "$BASE_SHA" HEAD
git diff --exit-code "$BASE_SHA" -- Cargo.toml Cargo.lock src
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
for name in bugs/nested-in-nonuniform bugs/nested-negative \
            bugs/nested-in-prop-container other/nested-container-universe; do
    file="target/${name#*/}.ndjson"
    tar -xOf "$ARCHIVE" "bad/$name.ndjson" >"$file"
    echo "$name"
    status=0; leanchecker --from-export "$file" || status=$?; test "$status" = 1
    status=0; "$HEAD_BIN" <"$file" || status=$?; test "$status" = 2
    status=0; "$release/examples/nested" <"$file" || status=$?; echo "probe: $status"
done
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BIN" "$HEAD_BIN"
```

All four raw files: Lean rejects (1); production returns `unsupported:
expression` (2) on the first `const`, **before** nested validation.

| Case | Lean kernel reason | First constant `ie` | Isolated probe only |
| --- | --- | ---: | --- |
| `nested-in-nonuniform` | `Box` parameters/levels | 1 | nonuniform container parameter |
| `nested-negative` | negative domain in auxiliary `Fn` | 1 | declines earlier empty group |
| `nested-in-prop-container` | mutual universe mismatch | 4 | declines `Sort u` parameter |
| `nested-container-universe` | mutual universe mismatch | 4 | container universe mismatch |

## Integration report (R-411)

Independent report P-1935 compared main `2181d3ce907755be703bd73575eca2a02f6b0d29`
with `1f7feba9f2e9e6ab8bd63aa5cb46e7e1108e325e`, which lacked that main
commit. Correct decisions fell from 49 to 47. Full Mathlib declined at
expression handling on both sides; nine other large valid cases were omitted.

Local replay compared that same main with provider merge
`41ed7408d71bec47eccf6778b92a10b3e6202466`. The ancestry check excludes
the old head and passes on the merge. On both lost cases the old binary
stopped at `unsupported: product as a binder domain`. Main and the merge
retry that check with `product::check` and agree with Lean:

| Input | Lean | Main and merge |
| --- | --- | --- |
| `bugs/open-term-cache-context` | application type mismatch at `f y` | `invalid: product type mismatch` |
| `tutorial/029_defEqLambda` | accepts | accepts |

The other four former domain declines still decline: tutorials 030–032 at
expression handling and 106 at product conversion. These are product changes
relative to the old head, **not nested gains**.

All 493 public inputs had identical exit codes and diagnostics on main and
the merge: 29/258 valid accepted, 20/235 invalid rejected (16 invalid,
4 malformed), 444 declined, zero wrong or lost decisions, crashes, timeouts
or other execution errors. The 29 accepted streams contained 29 checked
definitions on each side, excluding prefixes of incomplete streams.
**Zero additional fully checked declarations or completed inputs.**

This local run did not include Mathlib. Per P-2118, AC-13/15 remain on hold
for independent cb9adefe and full Mathlib reports on the **published C-39
snapshot**, not the provider merge. Record both SHAs, per-input changes,
omissions and checked counts; require zero wrong or lost decisions or errors,
passing CI including both proof sets, and independent review. If main moves,
refresh through the provider and repeat the comparison.
