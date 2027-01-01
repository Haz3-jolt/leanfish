# Checked natural literals (LEAN-62)

## Rule and boundary

The 3.2.0 `natVal` payload is a JSON string. The decoder adapts the decimal
parser from #14 (`3e6ecf85ea49`) to own the canonical bytes after the
line buffer is reused. After unescaping, require a
nonempty sequence of ASCII decimal digits. Store the significant bytes,
keeping one zero for an all-zero string. Neither parsing nor inference
converts the value to a machine integer. The narrower 3.1.0 profile still
declines the tag.

`CheckedGroup::natural` consumes the result of the [direct recursive
check](recursive.md), not the wire flags alone. Require exactly the family,
two constructors in checked index order and its checked direct recursor.
The first three signatures must be monomorphic, with canonical names and
literal shapes `Nat : Sort 1`, `Nat.zero : Nat`, `Nat.succ : Nat → Nat`.
Every reference to the family in these types has an empty universe list.
`check_records` installs the identity only after atomic publication. No
forward reference, axiom, alias or merely isomorphic family grants it.
Absent identity declines even a well-formed unused literal.

On use, `product::Checker` infers the family's constant, not its sort.
The literal is a closed leaf for lifting and substitution. For type
applications with matching heads the checker can compare concrete natural
indices. It counts only **explicit** checked successor applications and
compares the two decimal bases plus their offsets, with zero as a possible
base. Cancel common successors and propagate the remaining carry from the
right. This does not expand a literal into constructors. Distinct indices
under the same rigid local family are invalid; uncertain conversions
decline. Comparisons charge the existing work budget for successors and
blocks of 64 digits. There is no general recursor or arithmetic reduction.

## Checks

AC-1: Exercise authenticated typing, strict syntax, missing and forged
identities, wrong types, 120,000 digits and positive and unequal constructor
forms through release-compatible stdin. Test: `cargo test --locked --test cli naturals::`

AC-2: With Lean v4.38.0-rc1 on PATH, regenerate the checked-in export, check
`Init.Prelude`'s real Nat group and compare literal definitions and dependent
proofs, including changed indices and a wrong declared type. The pinned
scanner and empty-environment probes in `NaturalChecks.lean` are independent
of Rust. The reference kernel accepts a literal after an axiom named Nat
and after a renamed family with a binary successor; neither authorizes
leanfish literals. Test: `bash scripts/check-naturals.sh`

`bash scripts/check-proof.sh` includes these bounded Kani checks:

- `natural_identity`: a four-member model varies canonical lookup results,
  family level and parameters, direct-recursion marker and three constructor
  references. It assumes preceding group validation and publication.
- `decimal_and_typing`: all byte sequences of length 0–4, canonical value
  preservation and exact family identity conditional on a witness.
- `constructor_offset`: canonical one- to three-digit bases and any `u8`
  successor offset, compared against `u16` arithmetic.

These are not proofs of arbitrary-length parsing, JSON, name interning,
whole-group soundness, general conversion or the complete checker.

## Operator replay

AC-3: On the exact published base and head follow the [paired replay](structures.md#independent-operator-replay),
including `python3 scripts/check-arena.py "$archive" "$base" "$head"` and
`structures::frozen_progress` on full Mathlib in **both** trees. Require all
493 cases, no lost or wrong decisions or errors, the actual first stop,
publication counts and independent paired performance evidence. Additionally
require the head to check the original prefix at 352 and the complete enclosing
definition at 365. No corpus is needed by CI. Test: `cargo test --locked --release --lib natural::mathlib_enclosing_declaration -- --ignored --exact --nocapture < "$mathlib"`

On `eef75463ee49` plus this change the operator-supplied prefixes through
352, 365, 1297 and 6678 pass the pinned `leanchecker`. As an isolated
control, the original line 352 (`ie=253`, zero) passed both checkers after
the genuine Nat export, unused sort records to fill the expression table,
and `rawZero` adjusted to reference 253. This is not its original context.
On the **unmodified** stream the Rust release stops
at **197**, `proj` (13 signatures in four groups), so the strict prefix test
fails before reaching the literal. The pending shared projection/inference
integration is not in this checkout. No Mathlib advancement, new frozen
decisions or published-pair performance result is claimed from this run.
