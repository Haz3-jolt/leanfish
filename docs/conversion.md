# Release conversion (LEAN-61)

AC-1. Compare dependent terms under binders and check applications, lets,
transparent definitions, validated recursor computation and projections.
Respect opacity, declaration order, scope and universe instantiation. Require
typing evidence for eta, K and proof irrelevance. Cycles, missing premises and
exhausted budgets never establish equality.
Test: `cargo test --locked --workspace && cargo build --locked --release && bash scripts/check-release.sh target/release/leanfish`

AC-2. Compare independently exported compositions against pinned Lean; reject
invalid arguments, captured variables, changed universes, unequal endpoints and
data substituted for proofs. Use one conversion path and never reuse judgments
under a shadowed context.
Test: `cargo test --locked --lib typed_comparison_does_not_reuse_a_shadowed_context && cargo build --locked --release && bash scripts/check-conversion.sh && bash scripts/check-indexed.sh && bash scripts/check-products.sh`

AC-3. Run the proof gate and compare the exact published pair on the VM,
including the full Mathlib stream, CI and independent review. Test: `bash scripts/test-kani-setup.sh` and the Factory paired replay on the published revisions.

## Judgment and assumptions

`src/kernel/product/conversion.rs` extends the scoped `Checker` in
`src/kernel/product.rs`. It uses the existing arena and its declaration-local
interned syntax. Constant instances refer to normalized level vectors. The
interner identifies syntax, **not** typing judgments or conversion results.
There is no conversion cache. The compact checker can still discharge exact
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

The code absorbs the beta, delta, proof, function eta, structure eta and
uniqueness rules from LEAN-23/26/27/28/30/31 and adapts the retained
`47c645efbc02` projection guard and field selection to typed nodes. The
previous separate structure, indexed and enumeration computation paths no
longer decide reductions. Their bounded models and the original eta and
projection models do **not** prove the replacement evaluator.

## Verification scope

The new Kani harnesses in `src/kernel/product/conversion/proofs.rs` exercise
production helpers: beta versus zeta operand and spine consumption (0–3
arguments), exact constructor slicing (0–6 arguments) and overflow-safe
major position, structure eta eligibility (0–2 constructors, arbitrary flags
and index count), and the proof/data decision for arbitrary proposition tests
and potentially unavailable conversion evidence. Existing product harnesses
cover variable edits, lookup, product formation and application with an
abstract conversion callback. These are conditional steps, not proofs of
inference, recursion, general eta, uniqueness, scope restoration, descriptor
construction, the entire level solver or end-to-end soundness.

Run `cargo build --release --locked` before the differential scripts. Use
Lean `4b0b4e960f459d46bcc702df65fcda065cba602f` (4.38.0-rc1), with its
`bin` directory on `PATH`. `check-conversion.sh` exports each source case
independently and uses `jq` to mutate the recursive group. The composed
case combines let, polymorphic delta, recursor
computation and projection. The script requires matching exits on nineteen valid
and eighteen invalid inputs, including matching diagnostic categories. It runs
`check-eta.sh` with `--generated-only` for the four archive-independent cases.
`let_parameter_copies` and `let_field_relocation` compare shared, fresh and
relocated let domains with pinned Lean, including mismatched bodies and a
captured value. An additional unreachable let must still block release acceptance.
The script also compares four ordinary let successes and four one-change
failures against `leanchecker-paranoid`: a let in a binder domain (both
`nondep` flags), a dependent body, and reduction in a theorem type.
The direct-recursion controls distinguish convertible constructor domains from
exact generated recursor and rule annotations. Neutral majors and partial
constructors and recursors have disabled-eta controls.
The pair and singleton tests also change the selected field or minor. The
indexed suite now requires acceptance of the four computed call variants;
constructor-domain conversion, weak elimination and the incomplete indexed
stream still decline. The fixture and test names are never consulted by Rust.

## Local paired replay

Rust 1.100.0 locked release, base `26a35317856e6a6635420729cc6333c6354a6dc6`
versus the unstaged R-950 checkout. Binary SHA-256s, for identifying these
local measurements only: `7255c7e3fd1c5b1f06abb974295ba88c7ee0b961aad9cd8cd9be787904489834`
and `0b861576a7c3aa85f59d7cc42a34aeada4d85dd312e60a06d484694eaa4f2775`.
The Factory provider assigns the head Git SHA after handoff.

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
python3 scripts/check-arena.py "$archive" "$base" "$head"
bash scripts/check-eta.sh "$head" "$archive"
for binary in "$base" "$head"; do
    bash scripts/check-structures.sh --frontier target/operator-inputs/mathlib-512.ndjson "$binary"
done
```

| Frozen 493 | Base | Candidate |
| --- | ---: | ---: |
| Valid accepted / declined | 43 / 215 | 67 / 191 |
| Bad invalid / malformed / declined | 29 / 28 / 178 | 39 / 28 / 168 |
| Wrong accept / wrong reject / crashes / timeouts | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |

No losses. All 34 new decisions (paths omit `.ndjson`):

* Good `other/names-same-spelling`, `perf/identical-nesting`.
* Good `renovation/`: `017_lBoolElim`, `067_pBoxGet`, `071_pBoxEta`, `138_etaRuleK`.
* Good `tutorial/`: `006_betaReduction`, `007_betaReduction2`, `008_forallSortWhnf`,
  `018_levelParams`, `030_peano1`, `031_peano2`, `032_peano3`, `033_letType`,
  `034_letTypeDep`, `035_letRed`, `069_eqRec`, `070_nRec`, `099_ruleK`,
  `103_proofIrrelevance`, `105_proofIrrelevanceWhnf`, `106_proofIrrelevanceUnderBinder`,
  `113_funEta`, `114_funEtaDep`.
* Bad `bugs/`: `anonymous-name-nat-ble`, `def-undeclared-universe`,
  `def-undeclared-universe-imax`, `large-elim-prop-bool`.
* Bad `renovation/133_notUnitLikePi` and `tutorial/`: `009_forallSortBad`,
  `088_projNotStruct`, `100_ruleKbad`, `104_proofIrrelevanceBad`, `115_funEtaBad`.

Both stop at `HAdd`, record 190 (`structure shape`) on the supplied 512-record
Mathlib prefix. This is not a completed workload or a full Mathlib result.

Generate the two synthetic inputs with `python3 bench/generate.py target/bench61`.
For each completed input and each binary, measure `valgrind --tool=cachegrind
"$binary" < "$input"` once (Valgrind 3.22, simulated user-mode instruction
references, **not** hardware retired instructions). Separately use
`/usr/bin/time -f %M "$binary" < "$input"` with empty environment, ten pairs
alternating order, and report median peak RSS in KiB. All runs exited 0.

| Input | Base Ir | Candidate Ir | Base RSS | Candidate RSS |
| --- | ---: | ---: | ---: | ---: |
| Synthetic projections | 210216068 | 209324117 | 7994 | 8734 |
| Synthetic shared | 210618449 | 210565035 | 8156 | 8916 |
| Genuine `tests/fixtures/structures.ndjson` | 858863 | 1192316 | 2606 | 2698 |

RSS increased on both synthetic workloads and instruction references rose on
the genuine export. No overall speedup claimed. `perf_event_paranoid=4`
prevents local hardware counts. Full Mathlib, independent exact published-pair
replay and hardware measurements, CI and review remain operator gates.
