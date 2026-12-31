# Proof irrelevance (LEAN-27)

**Prerequisite, not release coverage.** On `a27137ea` the only type
comparison is equality of vectors of sorts and variables. Those vectors
cannot represent `F a` or `F b`. Comparing `a` and `b` as proofs belongs
in term conversion, not in the theorem's final type comparison. The module
is therefore built for tests and Kani only. No new release path accepts
anything, and no Lean process is used by the checker.

## Conversion contract

For `Γ ⊢ a : P` and `Γ ⊢ b : Q`, conclude `Γ ⊢ a ≡ b` by this rule only
if `Γ ⊢ P : Sort 0`, `Γ ⊢ Q : Sort 0` and `Γ ⊢ P ≡ Q`. In particular
`P : Prop` does not make **P** a proof: its type `Prop` has positive sort.
Nor does the existence of proofs of `P` and `Q` identify the propositions.

`src/kernel/proof_irrelevance.rs` takes one mutable `Conversion` context:

- `infer` must type each term independently in the same well-formed local
  context and universe scope. Under a binder, use the extended context and
  lift both sides consistently. Do not infer one side from the expected type.
- `is_prop` checks the sort **of the inferred type** after head reduction
  and level normalization. Only canonical zero qualifies.
- `convertible` compares the two inferred types with ordinary conversion,
  not their sorts, their raw syntax IDs or the original pair. Share the work
  budget. Never treat an in-progress pair as equal. A cycle or an exhausted
  budget must decline. No premise may depend on assuming this conclusion.

`Ok(false)` means this rule did not establish equality, not a rejection.
Errors propagate. For integration, enable the module alongside the scoped
product checker (LEAN-22), implement these operations on its conversion
context, and try the rule when comparing terms such as arguments of a
common family. Reuse the owners' let, beta and checked-definition reduction
(LEAN-20/23/26). General definitions, global references and checked equality
declarations remain separate prerequisites for the frozen examples.

## Evidence and limits

AC-1: The test adapter uses the existing `infer`, lifted lookup and normalized
type vector comparison. A product ending in a variable is propositional iff
that variable has sort zero in the extended telescope. Cases include changing
the context under the same de Bruijn indices, dependent substitution and
`imax 1 0` versus a positive universe under three binders. This is not a
general WHNF implementation. Test: `cargo test --locked --lib proof_irrelevance`

AC-2: `conversion_premises` checks the combinator for two symbolic inferred
types, arbitrary sort and normal-form identifiers, and a possible blocked
premise. `lifted_proof_variables` checks actual kernel lookup and sort checks
on six arbitrary binder entries and two arbitrary indices against an
independent absolute-slot specification. These Kani proofs do not verify a
future conversion adapter, normalization or end-to-end soundness. The
differential replay uses the [pinned Lean toolchain](../tests/fixtures/README.md)
on `PATH` including `leanexport` and `leanchecker`. It checks three Lean
source rejections and changes only the outer domain of `transportProof` to
`Type` in both its declaration and value for a negative NDJSON case.
Test: `bash scripts/check-proof.sh && python3 scripts/check-proof-irrelevance.py "$HEAD" "$ARCHIVE"`

| Input | Lean kernel | Locked release on this base |
| --- | --- | --- |
| `transportProof`, `proofUnderBinder` | accept | unsupported product domain |
| `transportData` mutation | reject | unsupported product domain |
| `reducedProof` (`id P`), `proofWithReducedSort` (`id Prop`) | accept | unsupported declaration |
| Frozen 103 / 104 | accept / reject | unsupported expression |
| Frozen 105 / 106 | accept / accept | unsupported declaration |

AC-3: Build both executables with `cargo build --release --locked`. Set
`BASE` to the saved base binary, `HEAD` to `${CARGO_TARGET_DIR:-target}/release/leanfish`
and `ARCHIVE` to `/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz`.
Local paired stdin replay: all 493 unchanged (258 valid declines; 227 bad
declines, 5 invalid, 3 malformed). Zero new decisions, wrong or lost decisions
or errors. The public archive excludes full Mathlib. Require independent
paired Arena and Mathlib reports for the published and integrated revisions,
no wrong or lost decisions or errors, CI and review before claiming gains.
Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`
