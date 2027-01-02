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
arena slot as the identity. The decoder and arena share one immutable digit
slice per distinct large value. A separate tag keeps these identities distinct
from small numbers. The checker never expands a literal into a chain of
constructors.

The scoped checker infers the authenticated family constant as the type.
Lifting and substitution preserve the closed leaf. Comparing a literal with
an explicit chain of checked `Nat.succ` applications consumes one existing
constructor per step. Thus `2` equals `Nat.succ (Nat.succ Nat.zero)`.
Comparing an interned large value with a successor still gives an unsupported
result. [Authenticated closed Nat.ble](nat-ble.md) compares the actual digits,
not the slot numbers. General recursion over positive literals and primitive
arithmetic remain open.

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
or zero from an optional witness). The `decimal_overflow` and
`natural_successor` proofs compare each bounded step with 64-bit arithmetic,
including the 32-bit boundary. These assume correct group validation,
publication and interning. They do not prove JSON parsing, unbounded decimal
normalization or end-to-end kernel soundness.

## Integrated prefix replay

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
