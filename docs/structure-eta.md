# Constructor eta: isolated conversion step

`src/kernel/structure_eta.rs` is compiled only for tests and Kani. At base
`e795b0b76a86`, `term::Expr` cannot represent constants or projections, the
decoder declines inductive semantics, and theorem and definition checking do
not offer general typed conversion. Neither decoder dispatch nor acceptance
changes here.

## Rule and handoff

Given a checked constructor spine on either side, compare it with a receiver
whose inferred type identifies a verified structure instance. Require a
nonrecursive, unindexed family with exactly that one constructor, identical
universe instances and exactly the parameter and field arguments. Compare the
parameter prefix at the receiver's instantiated parameter types. Then, in
declaration order, compare each field argument at the instantiated type of the
corresponding projection. No syntactic projection match is required. Only
`Ok(true)` establishes this rule; `Ok(false)` leaves other rules available.

The `StructureConversion` contract is an assumption, not a way to derive
metadata from input flags. Before activation:

- LEAN-12 must supply the shared checked declaration prefix and canonical names.
  Both sides' level keys must come from the same universe normalization scope.
- LEAN-15 must provide checked constructor ownership, telescope, group shape
  and eligibility. `instance` returns `Some` only with this evidence. Counts,
  `hasEta`, or a successful structural parse alone cannot supply it.
- LEAN-19 must adapt `field(instance, receiver, index)` to substitute parameters
  and earlier projections into the ordered field domains. Return the type and
  reduced term, **or a typed neutral projection** when `project` has no
  reduction. A missing term is not a successful comparison.
- The shared conversion engine must check both terms at the supplied type,
  share a finite budget and active obligations across callbacks, and provide
  terminating head inspection and receiver inference. Known nonconstructors
  and nonrecords return `None`; unresolved prerequisites return `Unsupported`.
  Repeated pairs in either order and exhausted fuel also decline. A bare
  constructor at a function alias is not a record; function eta is LEAN-28.

The adapter handoff is recorded on LEAN-30 (P-914, P-1123). Neither the test
model nor the proof model is a production implementation of those callbacks.

## Evidence and limits

Run `bash scripts/check-proof.sh` with the repository's pinned Kani. Three
harnesses call `structure_eta` itself on a one-level, one-parameter, two-field
model. `exact_instance` varies family, constructor, level, recursion, indices,
zero to two constructors and zero to four arguments (unwind 5). `typed_fields`
checks both orientations, the exact ordered typed calls and all combinations
of their three Boolean results. `bounded_reentry` checks an arbitrary fuel
counter and one prior obligation, including reversed re-entry, cleanup and
fuel consumption (both unwind 4). Each harness has three covers. These are
bounded checks of the Rust control flow, not proofs of projection substitution,
conversion soundness, unbounded termination or the release checker.

With the [pinned Lean distribution](../tests/fixtures/README.md) on `PATH`,
run `bash scripts/check-structure-eta.sh [archive]`. It generates `rebuild`,
checks the negative source diagnostics and runs the isolated Rust tests.
Lean and the Rust step agree on `Parcel.mk x.value = x` (yes), a different
field (no), and `IndexedParcel.mk (unpack x) = x` (no). The alias comparison
also terminates without eta success. These are corresponding typed examples,
not end-to-end checking of Lean exports by the isolated step.

Local results from `leanchecker --from-export` (4.38.0-rc1) and locked release
stdin, with a 30-second timeout per run. Every decline is exit 2,
`unsupported: expression`, at the first `const` shown (expression index).

| Export | Lean | First release blocker |
| --- | --- | --- |
| Generated `rebuild` | accept | `Parcel` (3) |
| `good/tutorial/111_structEta.ndjson` | accept | `Prod` (6) |
| `bad/tutorial/112_indexedStructEta.ndjson` | type mismatch | `Bool` (1) |
| `bad/bugs/eta-ctor-alias.ndjson` | type mismatch | `Bool` (1) |
| `good/renovation/136_etaCtor.ndjson` | accept | `True` (1) |

Local `python3 scripts/check-arena.py "$archive" "$base" "$head"` against
`e795b0b76a86` preserved all 493 public outcomes: 28 accepted, 19 rejected,
446 unsupported. No wrong or lost decisions, errors, earlier-blocker movement,
new fully checked exports or new checked declarations. This is **not** an
independent integrated replay. Require fresh paired public and full Mathlib
results against the current base on the published head, CI and independent
review before merge.
