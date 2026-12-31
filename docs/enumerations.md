# Empty types and enumerations: isolated prerequisite

**No release authorization.** With LEAN-12 (`7a013c839447`), the release
decoder reads 3.2.0 constants and checks group structure, but declines
unresolved inductive semantics. In the isolated checker, after validating
the last rule, `src/export/inductive/enumeration.rs` returns borrowed declaration
records in family, constructor-tag, recursor order. These are test-only inputs
for a future builder, not checked environment entries or permission to reduce.

- AC-1: Validate canonical empty and multi-constructor groups, recursor types
  and each computation rule. Test: `cargo test --locked --lib enumeration`
- AC-2: Check the implementation lemmas and compare positive and adversarial
  cases with pinned Lean, keeping unsupported prerequisites explicit.
  Test: `bash scripts/check-proof.sh && bash scripts/check-enumerations.sh`
- AC-3: Require independent paired public and full Mathlib runs on the
  integrated draft, no wrong or lost decisions or errors, CI and review.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and the paired Mathlib check below

## Rule

First run [LEAN-11 structural checks](inductives.md), including canonical
identity, constructor ownership, tag positions, exact recursor name, arities,
and rule membership. Require a single closed `T : Sort s` with zero or `n ≥ 2`
nullary constructors. No term or universe parameters, indices, fields, mutual
groups, unsafe declarations, recursion, K, eta or projections. Require each
constructor result to be exactly `T` with no universe arguments. In this
fragment there is no recursive argument to justify by positivity.

Use the normalized closed sort, not `hasLargeElim`, to determine elimination:

| Group | Motive | Recursor universe parameters | Rules |
| --- | --- | --- | --- |
| Empty, including an empty proposition | `T → Sort u` | `u` | none |
| Nonempty data | `T → Sort u` | `u` | one per constructor |
| Multi-constructor proposition | `T → Prop` | none | none |

Check `Π (M : T → Sort u) (b₀ : M c₀) … (bₙ₋₁ : M cₙ₋₁) (t : T), M t`
with `Sort u` replaced by `Prop` for small elimination. At minor `i`, `M` is
bound variable `i`; at the result it is `n+1`, and `t` is `0`. For each rule
look up the tag `i` by canonical constructor identity, not rule array order.
Check the *same* motive and minor domains on the RHS lambdas, followed by
exactly bound variable `n-1-i`. A swapped branch can pass a constant-motive
application type check but violates this equation. The walk checks generated
syntax, not general conversion. More than one million minor visits across
RHSs, or an arity shortfall ending in an application, declines.

## Evidence and limits

`enumeration_telescope` proves the actual prefix walk against an unrolled
specification for 0, 2 and 3 constructors with arbitrary names, classified
domains and missing steps. `enumeration_elimination` checks the policy for
all machine-word counts except one and checks the selector against the wider
equation `tag + index + 1 = n`. Both Kani harnesses passed, with all five
cover goals. These are not proofs of decoding, classification of arena nodes,
the major/result check, general telescope induction, registration or consistency.

`tests/fixtures/enumeration.ndjson` is an independently written `Switch`
example. The existing Lean export `inductives.ndjson` supplies `Hollow`,
`Sprout` (unsupported) and `Truce`. Tests retain flags that the release
decoder discards. The fixture reader uses the shared decoder and arena.
Only an `Expr::Const` with no level arguments can name a family or constructor.
`constants_follow_the_export_decoder` checks that 3.1.0 constants still
decline and anonymous constants are malformed. Parameter lookup uses decoded
`param` records. The reader stops at a definition or
theorem and is not a stream checker. `handoff_only_after_the_final_rule` tests
the two- and four-member batches, reversed storage order, and that a forged
last branch gives the consumer nothing.

`recursor_collision_withholds_the_entire_group` checks the batch against a
borrowed set of occupied canonical names before handoff. An occupied
`Hollow.rec` withholds `Hollow` without suppressing the independent `Truce`
batch. For `Switch`, wire ID 6 aliases `Switch.rec` at ID 4. The batch passes
with an empty namespace, but a collision at any member delivers nothing and
leaves the set unchanged. This is read-only preflight, not publication or a
test of rollback in the shared environment.

## Differential protocol

`bash scripts/check-enumerations.sh` requires the [pinned Lean toolchain](../tests/fixtures/README.md).
Lean checks the positive module, including the empty and binary signatures
and the computation equations. The negative module must produce exactly one
type mismatch per named case, identifying the expected signature and recursor
or the false equation. A parser error on the same line is not evidence.

Lean generates recursors rather than importing forged ones. For each signature
ascription, export the **candidate type** as the value of a definition. Move
the generated group after its expression dependencies, replace the recursor
type with that value and derive the minor count from the candidate telescope
(subtract motive and major). Drop the helper definition. For the false equation,
assign the `off` rule's RHS to the `on` rule, keeping the same motive and minors.
Run the isolated Rust check and the locked release on each resulting stream.

| Source check | Expected Lean result | Required isolated result |
| --- | --- | --- |
| `EmptySignature`, `SwitchSignature`, generated groups and true selections | success | complete batch |
| `MissingBranch` | `Switch.rec` type mismatch | inconsistent recursor parameters |
| `SwappedTags`, `WrongMotive` | `Switch.rec` type mismatch | incorrect motive or minor |
| `LargeChoice` | `ChoiceProof.rec` type mismatch | incorrect motive or minor |
| `selectedOn` used to claim `off` | equation type mismatch | incorrect branch |

**Required pinned differential passed in R-324.** `bash scripts/check-enumerations.sh`
ran with Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`)
and lean4export 3.2.0. The positive recursor examples use `noncomputable
section` so Lean checks their types without trying to generate executable
code for the recursors. The isolated checker accepted the four generated
groups and both signature ascriptions. All five Lean type mismatches matched
the isolated rejections in the table. These compare source judgments with
export mutations, not Lean importing a forged recursor.

CI runs this differential unconditionally with the pinned tools in a scratch
directory. The separate `bash scripts/check-enumerations.sh --fixtures` replay
passed on `Hollow`, `Truce`, the synthetic `Switch` and five mutations. It
cannot substitute for the differential. On the LEAN-12 refresh (R-624), both
checks passed. In each suite the locked release rejects `MissingBranch` with
exit 1 and `malformed: inconsistent recursor parameters`. The other ten
differential streams and seven fixture probes exit 2 with `unsupported: inductive
semantics`. This includes both the correct and forged `Switch.on` rules. The
structural rejection does not establish semantic validation.

## Public replay

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
mkdir -p target/arena
tar -xzf "$archive" -C target/arena --wildcards 'good/tutorial/03[678]*' 'good/tutorial/06[234]*' 'bad/tutorial/073*'
cargo build --locked --release
head="${CARGO_TARGET_DIR:-target}/release/leanfish"
for file in target/arena/{good/tutorial/{03[678],06[234]},bad/tutorial/073}_*.ndjson; do
    echo "$file"
    leanchecker-paranoid --from-export "$file" || echo "Lean: $?"
    "$head" <"$file" || echo "release: $?"
    cargo test --locked --lib inspect_enumerations -- --ignored --nocapture <"$file"
done
```

| Tutorial | First release stop before LEAN-12 (line) | Isolated groups only |
| --- | --- | --- |
| 036, 062 | `const` (10) | empty data passes |
| 037, 063 | `const` (7) | two constructors pass |
| 038, 064 | `const` (7) | same, then `TwoBool` has fields and declines |
| 073 | `const` (9) | empty proposition passes, LEAN-11 rejects the next recursor counts |

On these same raw exports, pinned `leanchecker-paranoid` accepted all six
valid streams and rejected 073 at `bogusRecursorFalse`: `BogusRecursor.rec`
expected one universe argument but got none. The isolated structural check
stops earlier. All seven release runs exited 2 with **zero verified declarations**.

Local locked release pair, `ed0932c51d12` versus R-324 on `131f843`,
cb9adefe (493 public streams, nine large valid cases omitted):

- Both accept 28/258 valid and reject 19/235 invalid (15 invalid, four
  malformed). Both decline 446. No gains, losses, wrong decisions or errors.
  No new checked enumeration decisions.
- First declines: 436 expressions, six product binder domains,
  two format versions, one axiom and one universe-parameter limit.
- Replaying each preceding definition/theorem prefix through its own EOF on
  both binaries verified 58 declaration occurrences on each: 28 in accepted
  streams, 29 before expression declines and one before a duplicate-name
  rejection. These are not counts of parsed records or additional verdicts.
- No full Mathlib input was mounted. The independent P-1312 comparison of
  `ed0932c51d12` and `d51e6c3ed37d` had the same public totals and both
  declined full Mathlib at an expression. Neither pair tests integration.

## Integration gate

P-1736 independently compared `8dbedd9c` and `6bcf84cd` with the same public
totals and both declining full Mathlib at an expression. R-376's local
locked-release replay on the refreshed checkout also returned 28 accepts,
19 rejects and 446 declines, including all seven tutorial stops above. This
is not an independent integrated pair or a gain in checked declarations.

The LEAN-12 refresh does not include LEAN-15's builder. The draft at
`773207b16a36` uses `[Signature; 3]` and a single constructor, not the `n+2`
signatures and distinct enumeration descriptor required here. After the
shared provider lands, replace the fixture's parameter lookup, retain flags
in production, and feed only a successful batch to `CheckedGroup`.
Preflight all names before one atomic publication, including a collision on
the last name. Do not add a second environment or enable application reduction
without a checked major and the corresponding kernel proof.

After integration, have the independent runner set `base` and `head` to the paired locked binaries,
`archive` as above and `mathlib` to the full valid export. Report the SHAs,
verified declarations and first stops separately from stream verdicts. Retain
CI and independent review even with unchanged decisions.

```bash
set -eu
python3 scripts/check-arena.py "$archive" "$base" "$head"
previous=2
for binary in "$base" "$head"; do
    status=0
    timeout 1h "$binary" <"$mathlib" 2>target/mathlib-stderr || status=$?
    echo "$binary: $status"
    cat target/mathlib-stderr
    case "$status" in
        0) test ! -s target/mathlib-stderr ;;
        2) test "$previous" = 2 && grep -q '^unsupported:' target/mathlib-stderr || exit 1 ;;
        *) exit 1 ;;
    esac
    previous=$status
done
```
