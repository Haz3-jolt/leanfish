# Constructor eta: isolated conversion step

`src/kernel/structure_eta.rs` is compiled only for tests and Kani. Base
`b24bf52a696d` checks [one-field structures](structures.md) and
[singletons](singletons.md) and validates projection payloads, but
`term::Expr` cannot represent projections. The
projection routine in `src/export/projection.rs` is also test/Kani-only.
Neither decoder dispatch nor release acceptance changes here.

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

- Use LEAN-12's shared checked declaration prefix and canonical names.
  Both sides' level keys must come from the same universe normalization scope.
- Adapt LEAN-15's checked groups to supply constructor ownership, telescope,
  group shape and eligibility, not just the structure recursor's field arity.
  `instance` returns `Some` only with this evidence. Counts,
  `hasEta`, or a successful structural parse alone cannot supply it.
- LEAN-19 must adapt `field(instance, receiver, index)` to substitute parameters
  and earlier projections into the ordered field domains. Return the type and
  reduced term, **or a typed neutral projection** when `project` has no
  reduction. A missing term is not a successful comparison.
- The shared conversion engine (LEAN-61) must check both terms at the supplied type,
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

`structure_eta_release_boundary` uses the checked `Token.rec` type from
`singletons.ndjson`. Given `motive : Token → Sort u`, `minor : motive Token.mint`
and `t : Token`, the result must have type `motive t`. Pinned Lean accepts
returning `minor` by singleton eta and rejects returning `t`. Both exports
decline in release at `constant in scoped product`, before conversion.

Local results from `leanchecker --from-export` (4.38.0-rc1) and locked release
stdin, with a 30-second timeout per run. Every decline is exit 2 before
eta comparison. Record numbers are one-based, from
`bash scripts/check-structures.sh --frontier "$export" "$binary"`.

| Export | Lean | First release blocker |
| --- | --- | --- |
| Generated `rebuild` | accept | `proj` (96), expression after `Parcel` (43) and `Eq` (91) |
| `good/tutorial/111_structEta.ndjson` | accept | `Prod` (64), structure shape |
| `bad/tutorial/112_indexedStructEta.ndjson` | type mismatch | `IndexedSingleton` (83), structure shape after `Bool` (35) and `True` (52) |
| `bad/bugs/eta-ctor-alias.ndjson` | type mismatch | `Box` (57), structure shape after `Bool` (35) |
| `good/renovation/136_etaCtor.ndjson` | accept | `CtorEtaT` (78), structure shape after `True` (24) and `Bool` (52) |

Local `python3 scripts/check-arena.py "$archive" "$base" "$head"` against
`b24bf52a696d` preserved all 493 public outcomes: 53 accepted, 68 rejected,
372 unsupported. No wrong or lost decisions, errors, earlier-blocker movement,
new fully checked exports or new checked declarations. This is **not** an
independent integrated replay. Require fresh paired public and full Mathlib
results against the current base on the published head, CI and independent
review before merge.
