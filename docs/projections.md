# Projection boundary (LEAN-19)

**Release typing and conversion (LEAN-60/61).** Decode exactly `typeName`, `idx` and
`struct` as unsigned 32-bit indices, resolving the name and the earlier
expression. Bad payloads are malformed. The retained LEAN-57 pending set
keeps a projection unsupported at EOF until a successful typing walk uses
it or the [inductive validator](inductives.md) verifies a relocated copy
of an already checked expression. This is not a cache of receiver types.

After the [structure schema](structures.md) verifies the family, constructor
and rule, record the constructor and the parameter and field counts from
the verified telescope on the family. The projection
flag alone never provides a descriptor. `kernel/product/projection.rs`
infers the receiver (including **all** constructor arguments), exposes the
family application via shared `whnf`, checks `projection_field` and
instantiates the checked constructor with the receiver's normalized levels.
Aliases unfold only from checked bodies at the receiver's level instance.
Require an earlier owner declaration and select metadata by the inferred
family, not the claimed owner. A verified multi-constructor family or a
mismatch with the claimed owner is invalid. Missing descriptors decline.
Substitute each actual parameter, then projections of earlier fields, into
the telescope. Select the next domain. This supports multiple fields,
including dependencies on earlier fields within the formation fragment.
The [release converter](conversion.md) separately reduces projections on
checked constructors. The original LEAN-19 model below is test/Kani-only.

**AC-1.** Check the instantiated receiver, select an existing field, substitute
the receiver's parameters, and reduce only on a matching, fully applied and
type-checked constructor. Decline unsupported dependencies and opaque types.
Test: `cargo test --locked projection`

## Original conditional rule (LEAN-19)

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
  inferred variable and selected argument. The parameter and field expressions
  are real arena nodes. The second constructor value is a distinct model ID
  used only for inference and selection. The inference callbacks are assumptions,
  not a proof of inference, universe instantiation or decoding.

**LEAN-77 AC-1.** Kani must verify `two_field_projection` within 120 seconds
with both field selections reachable. Test: `bash scripts/check-proof.sh`

The runner first builds this exact harness in `target/proof` with
`--only-codegen` so cold compilation does not consume the verification
window. Each command has a 120-second timeout and a 4 GiB virtual memory
limit. Neither compilation nor the simulated runs in
`scripts/test-kani-concurrency.sh` count as verification. The real run must
exit zero and report success and both covers. A timeout (124) without a
verdict is incomplete, not a counterexample.

## Differential checks

`tests/fixtures/prod-snd.ndjson` is byte-for-byte `good/tutorial/084_Prod.snd.ndjson`
from the frozen public `cb9adefe` archive. The unit comparison takes the
constructor domains and both accessors' expected codomains from the export.
It omits declarations and uses inert sort placeholders at constant/projection
slots to preserve arena indices; it reads the head and projections separately.
Renaming `Prod` in that comparison is synthetic. Neither that test nor the
constructor-spine tests count as validated declarations.

With `lean`, `leanexport` and `leanchecker` from the [pinned Lean
toolchain](../tests/fixtures/README.md) on `PATH`, run:

```bash
bash scripts/check-projections.sh
```

The script compiles `Projections.lean`, replays the original export and runs
`exported_reductions` (ignored by ordinary Cargo tests because it needs Lean).
`reduceSecond` and `reduceRight` prove the two constructor reductions by `rfl`.
For each equality the test substitutes the constructor application for `self`
in the exported accessor's `proj` and replays that expression in place of the
accessor call. It supplies `project` with the same payload, fixture constructor
domains, and argument types from the theorem's binders. It compares the result
type and reduced argument with the equality's type argument and right side.

Lean 4.38.0-rc1 and the isolated rule agreed on both reductions and rejected
three separate mutations of `reduceRight`: field 2, a `CargoPair` receiver,
and a forged `CargoPair` owner on a `RenamedPair`. The script also checks the
three kernel errors in `BadProjections.lean` (including a `Nat` receiver).
`Packed.value` is valid in Lean but its earlier-field dependency remains outside
the fragment. No Lean result is used for authorization. The prefix probe
stops at the first unconsumed `proj` with `unsupported: unchecked projection` (exit 2).
With LEAN-55 and shared conversion, the locked release checks both complete
exported pairs and the frozen `Prod` accessors. The CLI regression also
mutates the second accessor's field index and disables projection permission.

## Paired replay

Provider replay P-632 compared `f12a9b2ba103` with `7b8261fb37b3` on frozen
`cb9adefe`. P-758 repeated the comparison against `e795b0b76a86` with the
same results. To repeat the downloadable subset with locked releases via stdin:

```bash
python3 scripts/check-arena.py /opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz \
  "$BASE_BINARY" "${CARGO_TARGET_DIR:-target}/release/leanfish"
```

In those runs all 493 outcomes were unchanged: 28/258 valid accepted, 19/235 invalid
rejected (47 correct decisions), 446 declines, no wrong answers, lost
decisions or errors. Both full Mathlib runs declined on expressions. Nine
omitted large valid cases remain unassessed. Projections added zero verified
declarations and zero decisions.

With LEAN-15 (`f95da56cb891`), both `084` and the regenerated pair export
decline at `structure shape` on line 64, before the first projection on
line 70. Both have two parameters and two fields; the checked fragment
requires one of each. That earlier CLI declined even a `proj` after `NBox`.
The shared checker now tests successful and forged uses via `cargo test
--locked --test cli projections::`, including a swapped and an out-of-range
second field.
