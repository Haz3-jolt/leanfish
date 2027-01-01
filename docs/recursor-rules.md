# Recursor equations: isolated prerequisite (LEAN-46)

`src/export/inductive/equation.rs` checks one supplied rule, not a declaration.
Its executable caller is `Family::check_eliminator` in the [direct recursion
probe](recursive.md). The production library includes this module only for
Kani. The probe and the release direct-recursion validator share
`Family::eliminator_type`, which derives the type and ordered binder prefix
for direct families. If any field is a recursive function, the probe instead
checks the entire family against `Family::function_eliminator` because even
the other constructors' rules bind the higher-order minors.
Release builds and compares its own expected RHS terms for direct families
and [closed singletons](singletons.md) in `src/export/recursive.rs` before
publication. Small singleton elimination requires no rules. The isolated matcher neither
authorizes declarations nor changes reduction or release acceptance.

## Contract

Given a verified constructor, let `P` be the ordered parameters, motives and
minors, `m` its minor slot in `P`, and `F` its fields. For each direct recursive
field `i`, the owner supplies its target recursor `Rᵢ` and ordered levels `uᵢ`.
The only matching equation is

```text
fun P F => m F (Rᵢ.{uᵢ} P Fᵢ) ...
```

The calls enumerate only the recursive fields, in increasing order. The
checker verifies the constructor and field count, consumes annotated lambdas,
then peels applications from right to left. Each call must have exactly the
shared prefix and the designated field. Remaining applications must supply
all fields to the selected minor. At depth `d`, slot `s` denotes `#(d-1-s)`.
The probe's domain comparison uses absolute slots too, including within
nested products, so inserting motives and minors lifts parameter references.
Names of binders and implicitness are irrelevant. Constants and levels use
canonical identities; expression-table indices are pointers, not equality
evidence. Traversal follows the bounded expected shape, never evaluates a
supplied RHS and does not search for convertible alternatives.

`CheckedBranch` is a caller contract, **not** a certificate. The caller must
resolve references, check typing, positivity, parameter uniformity, the
eliminator and rule set, and supply the right minor and targets independently
of the rule. `Argument::Plain` is a known nonrecursive field, never a fallback
for an unknown target. Decline before constructing a branch when prerequisites
are missing. `TermView` can propagate `Unsupported` for unavailable comparisons;
`false` means a definite annotation mismatch in the exact fragment. An
`Invalid("computation rule")` here reports a schema mismatch, not a verdict on
general Lean convertibility. The test-only adapters assume the external Bool
and mutual family from the Lean sources, reconstruct the relevant prefixes and
compare the eliminator signatures. They do not validate arbitrary groups.

## Implementation proofs

Run `bash scripts/check-proof.sh` with Kani 0.69.0. The two equation
harnesses invoke `check_rule` and compare both
success and failure against independent explicit relations:

- `equation_binder_slots` (unwind 7): three prefix binders, one plain field,
  two possible minor slots, symbolic constructor/count, annotation labels,
  head and field variables, and a missing, exact or extra lambda. Both valid
  selections and a wrong annotation are reachable (3/3 covers).
- `equation_recursive_arguments` (unwind 10): two prefix binders and two
  direct fields with distinct targets. Symbolic fields, two three-argument
  calls, targets and single levels must agree exactly with the derived slots;
  the last application may be missing or repeated. Success, omission, extra
  call and swapped recursive arguments are reachable (4/4 covers).

These are bounded spine proofs, not arbitrary DAG or telescope proofs. The
proof view models annotation comparison with depth-labelled domains. It
assumes faithful resolution and comparison; parsing, the concrete recursive
domain matcher, metadata derivation, conversion, termination of reduction and
end-to-end soundness are not proved. Interleaved plain and recursive fields
are covered by concrete tests, not the two-call proof.

## Differential and release evidence

With the [pinned Lean toolchain](../tests/fixtures/README.md) on `PATH`:

```sh
cargo test --locked --test recursive --test recursor_rules
bash scripts/check-recursor-rules.sh
```

Lean 4.38.0-rc1 compiled `RecursorRules.lean` including the `rfl` controls.
The three false equations in `BadRecursorRules.lean` failed by type mismatch;
`repeatIssue` failed termination. A motive returning `Option Token` avoids
the trivial equality of all inhabitants of the singleton itself. Bundled
`leanexport` reproduced all four `rule-*.ndjson` files byte for byte.
`leanchecker --from-export` accepted them and rejected the 16 synthetic
RHS variants as invalid recursors, agreeing with the isolated matcher.
These include `Token.issue` instead of the minor, a call on that same
nullary constructor, `true` instead of the Bool field, swapped `Fork` fields
and calls, and `West.rec` instead of `East.rec` for `West.link`. The Lean
comparison is test-only and occurs after checking the Rust result.

The locked release executable accepts `Fork` through the direct schema,
`Token` through the singleton schema and `Flag` through the general structure
schema. `check_export` rejects all 12 `Fork` mutations and both `Token` mutations
at `recursor computation rule`. Substituting `true` for the bound `Flag` field
is an isolated mismatch, but release declines it (`structure conversion`)
without authorizing the group. Valid `West` still exits 2 (`group size`).

The script also streams unmodified `cb9adefe` `bad/bugs` files from the VM
archive to locked release `leanfish` and replays them separately with Lean:

| File stem | Lean rejection while replaying | First release stop |
| --- | --- | --- |
| `unit-rec-rule` | `badR` | line 26, `PUnit`: `invalid: recursor computation rule` |
| `rec-rule-wrong-arg` | `bad` | line 120, `Eq.ndrec`: `unsupported: constant in scoped product` |
| `rec-rule-ill-founded` | `boom` | line 137, `Or`: `unsupported: group size` |
| `nested-rec-rule-nfields` | `bad` | line 139, `Subsingleton`: `unsupported: structure formation or field` |

Both the `PUnit` prefix and the full `unit-rec-rule` stream exit 1. This
rejection is already present on the LEAN-56 base. The other three exit 2
after passing `False` and `Eq`;
the last two also pass `Bool`. The script checks the first unsupported line
by replaying prefixes, since `Or` and the previously blocking `False` give
the same `group size` diagnostic on their respective revisions.
None of these declines verifies a forged RHS.
Beyond the supported schemas, production needs verified branch layouts for the
missing single and mutual families (LEAN-15/18 and LEAN-37/40; handoff P-1203).
Nested and indexed calls need additional metadata and are not handled.

Local `scripts/check-arena.py` replay, `8de7d1f07ad463ab84623f0becc4e5fd3559a87f`
versus the R-1071 merge (`src` tree `ef5839887d559558c94006db858ff58fe0d2791d`):
all 493 outcomes unchanged. Both accepted 64 valid files, rejected 69 bad files
(41 invalid, 28 malformed) and declined 194 good and 166 bad files. No wrong
decisions, losses, crashes, timeouts or other errors. `structures::frozen_progress`
on the same paths reported 43,948 decoded records, 2,631 published signatures
and 757 published groups on each side, with identical first stops.
**Zero new fully checked files or verified declarations.** The 12 decisions
restored relative to the stale head are inherited, not equation-checker gains.
This is not independent measurement. Factory publication, paired public and
full Mathlib replay on the exact integrated head and refreshed base, CI and
independent review remain pending. Repeat the pair if either revision changes.
