# Projection boundary

**Release typing and conversion.** Decode exactly `typeName`, `idx` and
`struct` as unsigned 32-bit indices, resolving the name and the earlier
expression. Bad payloads are malformed. The pending set
keeps a projection unsupported at EOF until a successful typing walk uses
it or the [inductive validator](inductives.md) verifies a relocated copy
of an already checked expression. This is not a cache of receiver types.

After the [structure schema](structures.md) verifies the family, constructor
and rule, record the constructor and the parameter and field counts from
the verified telescope on the family. The projection
flag alone never provides a descriptor. [Projection inference](../src/kernel/product/projection.rs)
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
checked constructors. The original model below is test/Kani-only.

`cargo test --locked projection` exercises the isolated rule and the CLI
boundary. In [the stdin tests](../tests/cli/projections.rs),
`projection_requires_verified_declarations` checks the complete `Prod`
export and rejects forged uses. `unused_projection_is_not_checked_by_structure_publication`
shows why just appending a projection to a checked group isn't enough.

## Original conditional rule

`DataStructure` is a private borrowed view constructed **only by the fixtures
and proof**, not a verifier for declarations. Activation requires connecting
it to a verified nonrecursive, unindexed, single-constructor **data** group
in the shared environment. Exclude `Prop` and possibly-`Prop` structures. Derive the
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

The [proof runner](../scripts/check-proof.sh) runs `two_field_projection`
first. It requires verification to succeed within 120 seconds **and** both
field selections to be reachable. A passing assertion alone could miss a
field if the model excluded its index.

## Differential checks

`tests/fixtures/prod-snd.ndjson` is byte-for-byte `good/tutorial/084_Prod.snd.ndjson`
from the frozen public `cb9adefe` archive. The unit comparison takes the
constructor domains and both accessors' expected codomains from the export.
It omits declarations and uses inert sort placeholders at constant/projection
slots to preserve arena indices; it reads the head and projections separately.
Renaming `Prod` in that comparison is synthetic. Neither that test nor the
constructor-spine tests count as validated declarations.

With Python 3.10 or newer and `lean`, `leanexport` and `leanchecker` from
the [pinned Lean toolchain](../tests/fixtures/README.md) on `PATH`, run:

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
the isolated model. No Lean result is used for authorization. The [prefix
probe](structures.md#independent-operator-replay) stops at the first unconsumed
`proj` with `unsupported: unchecked projection` (exit 2).
The release checker handles the complete exported pairs and the frozen `Prod`
accessors. The CLI regression also mutates the second accessor's field index
and disables projection permission.

## Paired replay

An earlier replay compared `f12a9b2ba103` with `7b8261fb37b3` on frozen
`cb9adefe`. To repeat the downloadable subset, set `ARCHIVE` to the
[public tarball](performance.md#local-arena-replay) and `BASE_BINARY` and
`HEAD_BINARY` to the respective locked release binaries:

```bash
python3 scripts/check-arena.py "$ARCHIVE" "$BASE_BINARY" "$HEAD_BINARY"
```

In that comparison all 493 outcomes were unchanged: 28/258 valid accepted, 19/235 invalid
rejected (47 correct decisions), 446 declines, no wrong answers, lost
decisions or errors. The separate Mathlib comparison also ended in declines.
The downloadable subset alone cannot reproduce that comparison.

The older one-field validator at `f95da56cb891` declined the two-field
group in tutorial 084 before reaching a projection. At
`eef75463ee4932f5950d07bb4b23786732f87c82`, running the release binary on
`tests/fixtures/prod-snd.ndjson` reaches `unsupported: expression` instead.
Both statuses are 2. Neither run verified the projection.
