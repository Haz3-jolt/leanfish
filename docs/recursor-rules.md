# Recursor equations: isolated prerequisite (LEAN-46)

`src/export/inductive/equation.rs` checks one supplied rule, not a declaration.
Its executable caller is `Family::check_eliminator` in the [direct recursion
probe](recursive.md). The production library includes this module only for
Kani. The probe uses `Family::eliminator_type` to derive the type and ordered
binder prefix for direct families. If any field is a recursive function, it instead
checks the entire family against `Family::function_eliminator` because even
the other constructors' rules bind the higher-order minors.
Release independently checks the telescope, minor, fields and recursive calls
in `src/export/inductive/schema.rs` (`rule`, `rule_application` and `hypothesis`)
before publication. The isolated matcher neither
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

The locked release executable accepts `Token`, `Flag`, `Fork` and `West`.
`check_export` rejects all 16 mutations at `inductive eliminator or rule`,
including the wrong `Flag` argument and the wrong mutual target. It still
declines a group marked as nested. These results are inherited from the
pinned production schema, not new acceptance authority for the probe.

The script also streams unmodified `cb9adefe` `bad/bugs` files from the VM
archive to locked release `leanfish` and replays them separately with Lean:

| File stem | Lean rejection while replaying | First release stop |
| --- | --- | --- |
| `unit-rec-rule` | `badR` | line 26, `PUnit`: `invalid: inductive eliminator or rule` |
| `rec-rule-wrong-arg` | `bad` | line 276, `W`: `invalid: inductive eliminator or rule` |
| `rec-rule-ill-founded` | `boom` | line 249, `Classical.choice`: `unsupported: axiom` |
| `nested-rec-rule-nfields` | `bad` | line 651, `T`: `unsupported: nested inductive recursors` |

The script checks the prefix just before each stopping declaration, the prefix
including it and the full stream. Before `PUnit` there is no checked declaration;
the other three preceding prefixes pass. Ending at an intermediate projection
instead can report an unchecked expression before its enclosing declaration.
Neither exit 2 verifies a forged RHS. The isolated interface needs additional
metadata for nested and indexed calls (family owners LEAN-15/18 and LEAN-37/40;
handoff P-1203).

## Paired replay

Local R-1456 replay compared `980cb04a4576aa904062e6c39812ba81452cebc6`
with provider merge `ff300307fe675667db4e1a923a875d880ed0d9f9`. The base
was both the second parent and the merge-base. Both locked release binaries
accepted tutorial 044 and rejected 116 and 117 as malformed. On all 493
`cb9adefe` inputs, `scripts/check-arena.py` reported identical outcomes:
172 valid accepts, 157 bad rejections (128 invalid, 29 malformed), 86 good
and 78 bad declines. No wrong decisions, losses, crashes, timeouts or other
replay errors. `structures::frozen_progress` reported identical first stops,
392,959 decoded records, 12,044 published signatures and 2,146 published
groups on each side. **Zero new fully checked files or verified declarations.**

This local pair does not cover the newer main reported in P-9891 or full
Mathlib. Before independent replay, check the published C-33 revision against
freshly updated `origin/main` in the operator checkout:

```sh
set -eu
head=$(factory change status C-33 --output json | jq -er .head_sha)
base=$(git rev-parse origin/main)
test "$(git rev-parse HEAD)" = "$head"
test "$(git rev-parse "$head^2")" = "$base"
test "$(git merge-base "$head" "$base")" = "$base"
```

Stop on drift and request a provider refresh. The independent tutorial
controls, 493 cases and full Mathlib, proof replay, CI and review remain
pending on the published pair. Record both revisions and outcomes on the
board; repeat if either revision changes.
