# Projection boundary (LEAN-19)

**Prerequisite only.** Release builds decode exactly `typeName`, `idx` and
`struct` as unsigned 32-bit indices, resolving the name and the earlier
expression. Bad payloads are malformed. Even a well-shaped projection after
a valid theorem still returns `Unsupported`. The semantic module is compiled
only for tests and Kani. There is no projection registration or second
declaration environment.

**AC-1.** Check the instantiated receiver, select an existing field, substitute
the receiver's parameters, and reduce only on a matching, fully applied and
type-checked constructor. Decline unsupported dependencies and opaque types.
Test: `cargo test --locked projection`

## Conditional rule

`DataStructure` is a private borrowed view constructed **only by the fixtures
and proof**, not a verifier for declarations. Activation requires LEAN-15's
verified nonrecursive, unindexed, single-constructor **data** group in LEAN-12's
shared environment. Exclude `Prop` and possibly-`Prop` structures. Derive the
canonical heads, instantiated parameter sorts and ordered field domains from
the checked type and constructor signatures, in the caller's universe scope.
Never derive permission from `hasProjections`, counts or the exporter's flags.
The kernel must infer the actual receiver's type and expose its constructor
spine only when justified, in the same arena and local context as argument
inference. Those obligations are not discharged here.

The isolated rule checks owner, levels, type argument count and parameter
sorts. Its fragment uses local type variables and fields of the form
`A → B → … → C` (including just `C`), where each component refers to a
structure parameter. For field `i` under `d` products, index `k` selects
parameter `n - 1 - (k - d - i)` in declaration order. Lift its caller index
by `d`. Checked arithmetic declines earlier fields, local dependencies,
free indices and overflow. The result uses the kernel's result-first order.
Other component shapes, including opaque applications, decline. A neutral
receiver gives no reduction. For a constructor, require the same levels,
identical parameter prefix, exactly one argument per field and a matching
inferred type for **every** argument before selecting argument `n + i`.
This is not general definitional equality or complete `HAdd` support.

`bash scripts/check-proof.sh` runs two bounded implementation proofs:

- `parameter_selection_and_lift`: 0–3 parameters, arbitrary machine indices,
  depth and preceding field count, compared to widened arithmetic.
- `two_field_projection`: the actual rule on two distinct type variables,
  two fields and a fixed argument sequence. Vary descriptor availability,
  all three input heads, index and constructor arity 0–5. Check both the
  inferred variable and selected argument. The inference callbacks are
  assumptions, not a proof of inference, universe instantiation or decoding.

## Differential checks

`tests/fixtures/prod-snd.ndjson` is byte-for-byte `good/tutorial/084_Prod.snd.ndjson`
from the frozen public `cb9adefe` archive. The unit comparison takes the
constructor domains and both accessors' expected codomains from the export.
It omits declarations and uses inert sort placeholders at constant/projection
slots to preserve arena indices; it reads the head and projections separately.
Renaming `Prod` in that comparison is synthetic. Neither that test nor the
constructor-spine tests count as validated declarations.

With the [pinned Lean toolchain](../tests/fixtures/README.md), run the pending
source differential. `reduceSecond` and `reduceRight` require reduction by
`rfl`. `Packed.value` is valid in Lean but outside this fragment. The three
negative declarations exercise an out-of-bounds field, a non-structure receiver
and a different structure with the same field type. Failed declarations do
not have successful Lean exports.

```bash
set -eu
mkdir -p target
lean -R tests/fixtures -o target/Projections.olean tests/fixtures/Projections.lean
LEAN_PATH=target leanexport Projections -- CargoPair.second RenamedPair.right BinaryOp.run \
  readSecond readRight readPacked reduceSecond reduceRight > target/projections.ndjson
if lean tests/fixtures/BadProjections.lean >target/bad-projections.log 2>&1; then exit 1; fi
test "$(grep -c 'error: (kernel)' target/bad-projections.log)" = 3
cargo build --release --locked
bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in tests/fixtures/prod-snd.ndjson target/projections.ndjson; do
  status=0
  "$bin" < "$file" || status=$?
  test "$status" = 2
done
LEANFISH_TEST_BIN="$bin" cargo test --locked --test cli projection
```

## Paired replay

Local locked releases, `a27137e` versus this change, via stdin:

```bash
python3 scripts/check-arena.py /opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz \
  "$BASE_BINARY" "${CARGO_TARGET_DIR:-target}/release/leanfish"
```

Both: 0/258 valid accepted, 8/235 invalid rejected (5 invalid, 3 malformed),
485 unsupported; no changed decisions, wrong answers, lost decisions or errors.
No additional verified declarations. `084` stops at the first `const` on
line 21, before the group at 64 or projections at 70 and 79. Full Mathlib was
not available locally; record 197 is a target, not measured progress. The
provider draft still needs independent paired runs, Lean source comparison,
review and CI. Recheck all of these after integration.
