# When do two terms count as equal?

An argument can have the right type even if the exported nodes don't match.
For example, a checked definition might give the expected type another name.
The release checker can unfold that definition and compare the results.
It can't do the same with a theorem: only the theorem's type is available.
Conversion works under binders and within a work budget. Neither a cycle nor
an exhausted budget establishes equality.

## Judgment and assumptions

[Conversion](../src/kernel/product/conversion.rs) extends the scoped `Checker` in
`src/kernel/product.rs`. It uses the existing arena and its declaration-local
interned syntax. Constant instances refer to normalized level vectors. The
interner identifies syntax, **not** typing judgments or conversion results.
The checker doesn't cache equality judgments between arbitrary terms.
The compact checker can still discharge exact
judgments without conversion. On a supported profile its `Unsupported` result
restarts the complete judgment with a fresh scoped checker. An invalid
judgment never triggers a second chance. No external verdict enters this path.

* `infer` validates operands before comparing their types. Applications expose
  the function's type, compare the actual argument type with the domain and
  instantiate the codomain with the argument. Lets check the annotation and
  value even when unused, lift the value at each lookup in the body and
  substitute it out of the inferred type. The theorem gate
  independently requires the declared type to inhabit `Sort 0`. A pending
  let or projection never reached by a checked declaration prevents exit 0.
* `whnf` works on typed terms. Beta consumes the first argument; zeta consumes
  none. Both use the same `Edit` as application inference. Lift only free
  variables, increasing the cutoff in binder bodies, including the let body
  but not its annotation or value. Reapply outstanding arguments in order.
  Delta uses only a previously published safe `def` body. A hint named
  `opaque` does not turn a definition into an opaque declaration. Theorems
  publish no body and actual `opaque` declarations still decline. Enter a
  simultaneous level substitution with a fresh raw-level memo, restore the
  caller on both success and failure, and share its normal-form interner.
* The existing group validators check telescope shapes and computation rules
  before atomic publication. `src/export/inductive/formation.rs` retains
  checked constructor IDs, arities and RHSs. For iota, locate the major after
  parameters, motives, minors and indices. Instantiate the matching rule with
  the recursor universes. Apply the prefix **without indices**, then the
  constructor fields **without parameters**, then any excess arguments.
  K additionally requires a checked fieldless constructor, a proposition and
  equality of the constructor result with the major's type. This last check
  rules out collapsing a proof between distinct data endpoints.
  For an unindexed, eta-enabled structure with projections, rebuild a neutral
  major by applying the unique constructor to the parameters and all field
  projections in order. Infer this application and compare its type with the
  major's type before iota. A [closed singleton](singletons.md) has no fields
  to project. Without a checked computation rule the recursor does not reduce.
* Projection typing checks the receiver, owner, structure eligibility, arity
  and index. Instantiate the constructor telescope with the parameters and
  preceding projections. Reduction requires the actual constructor with its
  full field count; a neutral receiver stays stuck. The two-field test publishes
  the actual `Prod` group through the [structure validator](structures.md)
  before checking both field offsets. Later fields can depend on earlier
  fields; their types use projections of the same receiver.
* `defeq` compares domains before extending the context for bodies. It tries
  congruence on applications and projections and compares normalized universes.
  The typed fallback infers **both** types in the current context and requires
  conversion of those types. Proof irrelevance requires both types themselves
  to inhabit `Sort 0`. A lambda is compared with a function applied to a fresh
  variable after lifting. Partial K and eta-enabled structure recursors can
  similarly be extended to their major; the comparison requires an actual
  head step. For a partial constructor, extend through the remaining products
  only if the result family certifies that constructor for eta. Structure eta
  requires a checked eta-enabled nonindexed structure, comparing every field
  against the corresponding projection. The uniqueness check descends through
  product codomains and all fields of an eta-eligible single constructor with
  previous fields in context. An empty constructor list is not a singleton.
* Recursive calls spend descending fuel; all walks also share the checker's
  100,000-step budget. There is no assumption that a revisited pair is equal.
  Exhaustion declines, including a cyclic body in the internal corruption
  test. Declaration order forbids such cycles in ordinary definitions. These
  are work limits, not a bound on input size or memory consumption.

The [compact recursor checks](products.md) can still decide certain
applications directly. Bounded proofs of specialized application checks
or the original [eta](eta.md) and [projection](projections.md) models do
**not** establish correctness of the shared evaluator.

## Verification scope

The [Kani harnesses](../src/kernel/product/conversion/proofs.rs) exercise
production helpers: beta versus zeta operand and spine consumption (0–3
arguments), exact constructor slicing (0–6 arguments) and overflow-safe
major position, structure eta eligibility (0–2 constructors, arbitrary flags
and index count), and the proof/data decision for arbitrary proposition tests
and potentially unavailable conversion evidence. Existing product harnesses
cover variable edits, lookup, product formation and application with an
abstract conversion callback. These are conditional steps, not proofs of
inference, recursion, general eta, uniqueness, scope restoration, descriptor
construction, the entire level solver or end-to-end soundness.

Run `cargo test --locked --lib typed_comparison_does_not_reuse_a_shadowed_context`
for a scope regression. To compare with Lean, use `jq` and the
[pinned toolchain](../tests/fixtures/README.md) on `PATH`:

```sh
cargo build --release --locked
bash scripts/check-conversion.sh
bash scripts/check-indexed.sh
bash scripts/check-products.sh
```

The [conversion script](../scripts/check-conversion.sh) exports each source
case independently and uses `jq` to mutate the recursive group. The composed
case combines let, polymorphic unfolding, recursor computation and projection.
The script requires matching exits on valid and invalid inputs and checks
diagnostic categories. It runs
`check-eta.sh` with `--generated-only` for the archive-independent cases.
`let_parameter_copies` and `let_field_relocation` compare shared, fresh and
relocated let domains with pinned Lean, including mismatched bodies and a
captured value. An additional unreachable let must still block release acceptance.

For [ordinary lets](products.md#verification), the script compares four
valid examples and four single edits that invalidate them against
`leanchecker-paranoid`. The examples cover a let in a binder domain with
each value of `nondep`, a dependent body and reduction in a theorem type.

The direct-recursion controls distinguish convertible constructor domains from
exact generated recursor and rule annotations. Neutral majors and partial
constructors and recursors have disabled-eta controls.
The pair and singleton tests also change the selected field or minor.
The [indexed suite](indexed.md) checks computed calls, convertible constructor
domains and small elimination. The fixture and test names are never consulted
by the checker.

## Interpreting measurements

The pre-integration report at
`33c54438ad98691354c79accf37a49d319593d74:docs/conversion.md` used a local
candidate and a Mathlib prefix. Its simulated instruction references are
not retired hardware instructions. For a reproducible snapshot of the
combined checker, see the [local replay](performance.md#local-arena-replay).
For a release comparison use [separate builds](structures.md#independent-operator-replay)
and check the entire Mathlib stream, not just its prefix.
