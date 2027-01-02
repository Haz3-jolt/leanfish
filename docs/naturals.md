# Checked natural literals

## Acceptance boundary

The 3.2.0 decoder requires a `natVal` JSON string of one or more ASCII
decimal digits after unescaping. It checks the expression index and syntax
even if the literal is unused. The 3.1.0 profile still declines this tag.

`CheckedGroup::natural` consumes the result of the [inductive
checker](inductives.md), not a name or the export flags alone. Require exactly
the family, two constructors in checked index order and the checked direct
recursor. Require the canonical names and monomorphic signatures
`Nat : Sort 1`, `Nat.zero : Nat`, `Nat.succ : Nat → Nat`, including empty
universe lists on all three references to the family. `check_records` installs
the witness only after atomic publication. An axiom, alias, forward reference
or merely isomorphic group cannot authorize even an unused literal.

After removing leading zeros, decode zero as the checked `Nat.zero` constant.
Store positive values up to the 32-bit unsigned maximum directly. If a
decimal step overflows, intern the full significant digits and use their
arena slot as the identity. The arena stores one immutable digit
slice per distinct large value. A separate tag keeps these identities distinct
from small numbers. The checker never expands a literal into a chain of
constructors.

The scoped checker infers the authenticated family constant as the type.
Lifting and substitution preserve the closed leaf. Comparing a literal with
an explicit chain of checked `Nat.succ` applications consumes one existing
constructor per step. Thus `2` equals `Nat.succ (Nat.succ Nat.zero)`.
The same predecessor operation supplies the field for positive literal iota.
[Authenticated closed Nat.ble](nat-ble.md) compares the actual digits of
both input literals and computed predecessors, not their slot numbers.

## Positive literal iota (LEAN-81)

After finding a checked recursor and reducing its major, require the literal
and recursor to belong to the published Nat family. Expose `Nat.succ` at the
empty universe instance with one field: `Nat.zero` for one, otherwise the
compact predecessor. Ordinary iota selects and instantiates the validated
successor RHS. It receives the original motive and both minors followed by
the field; trailing arguments are reapplied. The RHS supplies the recursive
call on that field, shared as syntax, not normalized in advance. Ignoring the
induction hypothesis never requires traversing the predecessor chain. This
does not authorize any native arithmetic operation.

Charge one spine visit, plus the entire digit length before copying an
interned value. Borrow through trailing zeros, drop a leading zero and retry
small encoding, including `4294967296 → 4294967295`. Reuse a matching arena
ID first. Other results occupy disjoint IDs after the immutable arena pool
in the current store only. Missing evidence or digits, exhausted IDs, fuel or
visits decline. The newly reachable `Lean.SourceInfo` has a root `optParam`
field whose annotation Lean omits in the generated eliminator. Decline such
fields rather than rejecting a valid export or relaxing exact schema checks.

AC-1: Compare pinned Lean with release stdin for zero, positive, dependent,
overapplied large and boundary cases, bad branches, wrong results and forged
rules. Check resource failure, sharing and the bounded proofs.
Test: `bash scripts/check-naturals.sh && bash scripts/check-release.sh target/release/leanfish && cargo test --locked --lib local_predecessors && bash scripts/check-proof.sh`

AC-2: On AWS build both exact published revisions with `cargo build --locked
--release` and record both commit and binary hashes on the board. Require a
new decision on the frozen 493 with no losses, wrong verdicts or errors;
check full Mathlib separately on both and report first blockers. Repeat on
refresh and require CI and independent review on that same head.
Test: `check_positive_nat_pair "$ARCHIVE" "$BASE" "$HEAD" "$MATHLIB"`

```bash
check_positive_nat_pair() (
    set -euo pipefail
    sha256sum "$2" "$3"
    changes=$(python3 scripts/check-arena.py "$1" "$2" "$3")
    printf '%s\n' "$changes"
    grep -Eq '(good: unsupported: .* -> accepted|bad: unsupported: .* -> invalid)$' <<< "$changes"
    previous=2
    for binary in "$2" "$3"; do
        status=0
        diagnostic=$(timeout 600 "$binary" < "$4" 2>&1) || status=$?
        printf '%s Mathlib exit=%s %s\n' "$binary" "$status" "$diagnostic"
        [[ $status == 0 && -z $diagnostic || $previous == 2 && $status == 2 && $diagnostic == unsupported:* ]]
        previous=$status
    done
)
```

Local locked release comparison against `edc9e216` on `cb9adefe`: 177 → 178
valid accepts and 158 → 161 invalid rejections; 158 → 154 declines, no losses,
wrong verdicts or execution errors. Of the 75 former positive recursor stops,
43 reach the scoped product limit and 19 decline
an expression. This is not independent replay or a full Mathlib result.

## Checks

AC-1: Verify syntax, missing and forged groups, wrong types, canonical
indices and a 120,000-digit literal via stdin. Test: `cargo test --locked --test cli naturals::`

`bash scripts/check-naturals.sh` uses the pinned Lean v4.38.0-rc1 tools to
regenerate `tests/fixtures/naturals.ndjson` from `Naturals.lean`, probe the
scanner and empty environment, and compare successful declarations, unequal
indices and a wrong type. The default Lean kernel accepts a literal behind
an axiom named Nat or a renamed group with binary successor; neither is
sufficient here. These comparisons are test-only.

`bash scripts/check-proof.sh` includes `natural_identity` (four signatures,
symbolic canonical names, family sort and polymorphism, direct marker and
constructor references) and `decimal_and_typing` (all byte strings of length
0–4, preservation of the canonical value and selection of the exact family
or zero from an optional witness, and canonical decrement for positive inputs).
`natural_successor` also checks witness and family agreement, the zero field
for one, the exact positive field otherwise, and propagation of failed large
predecessors. The `decimal_overflow` and
`natural_successor` proofs compare each bounded step with 64-bit arithmetic,
including the 32-bit boundary. These assume correct group validation,
publication and interning. They do not prove JSON parsing, unbounded decimal
normalization or end-to-end kernel soundness.

## Historical integrated prefix replay

AC-2: Check through the definitions
at 365 and 1462, not just the `natVal` records at 352 and 1441.
Test: `cargo test --release --locked --lib natural::mathlib_literal_declarations -- --ignored --exact < "$absolute_prefix"`

With `absolute_prefix` pointing to the supplied `mathlib-11086.ndjson`,
run the following in the release checkout:

```sh
echo "$absolute_prefix" | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

The base kernel at `9f68136a` stopped at 352 (`natVal`, 25 declarations, 6 groups).
With this decoder and witness, the integrated product `View` and `Node`
carry the same closed literal through lowering and infer `Const(family, 0)`
(empty universe instance). Inductive schema copies require equal leaves.
The integrated recursor must decline a positive literal major when no
constructor view is available. The replay reached 3124 (174 declarations,
30 groups), in `Nat.le_of_ble_eq_true.match_1_1`: reduction of `Bool.rec`
needs `Nat.beq (Bool.ctorIdx true) (Bool.ctorIdx false)`. Without that
decline the integrated comparison reports a product type mismatch against
`False`. The integrated build stopped at the same record on the full export.
This measures progress through a prefix. Full Mathlib checking remains open.

In a separate scratch-only conversion probe, exposing one checked successor
for the matching recursor major moved the stop to `Nat.pow_pos._f` at 8915
(314 declarations). Using the same view against an explicit checked successor
reached `Lean.SourceInfo` at 9466 (347 declarations, 43 groups), with an
`invalid: inductive eliminator or rule` diagnostic. The probe charged the
full digit length before copying, interned predecessors locally and checked
budget failure and pending-expression rollback. Neither probe adds a
production reduction rule; the next mismatch is not a claim that Lean's
export is invalid.

## Closed powers

Names select a candidate, not a reduction. Require the published Nat witness,
the checked family and recursor, and transparent monomorphic definitions of
add, mul and pow with the exact binary Nat type. With all native rules disabled,
check these conversions under two fresh Nat binders `a, n`:

| Operation | At zero | At `succ n` |
| --- | --- | --- |
| `add a` | `a` | `succ (add a n)` |
| `mul a` | `zero` | `add (mul a n) a` |
| `pow a` | `succ zero` | `mul (pow a n) a` |

The checker restores the context and caches only the completed yes/no answer
for its single candidate and immutable declaration environment. Errors propagate.
Every use still requires the same head, no universe arguments and exactly two
closed operands. No result or term equality is cached. Open terms, nonmatching
definitions and operands not reduced to zero or compact literals use ordinary
conversion. This rule does not enable native addition or multiplication.

Parse operands as `u64`; require exponent below 64. Starting at one, charge
one visit per multiplication, compute in `u128`, and fall back if the exact
product no longer fits `u64`. Return the zero constructor or a positive literal,
reserving 20 digit visits for the latter. Reuse the existing arena ID for
matching wide digits, otherwise intern in the checker's predecessor pool.
Exhausted budgets are never evidence of equality. See the [paired replay](scoped-product.md).
