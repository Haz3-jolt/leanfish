# Checked natural literals

## Acceptance boundary

The 3.2.0 decoder requires a `natVal` JSON string of one or more ASCII
decimal digits after unescaping. It checks the expression index and syntax
even if the literal is unused. The 3.1.0 profile still declines this tag.

[`CheckedGroup::natural`](../src/export/structure/natural.rs) consumes the
result of the [inductive checker](inductives.md), not a name or the export
flags alone. It requires exactly the family, two constructors in checked
index order and the checked direct recursor. It checks the canonical names
and monomorphic signatures
`Nat : Sort 1`, `Nat.zero : Nat`, `Nat.succ : Nat → Nat`, including empty
universe lists on all three references to the family. `check_records` installs
the witness only after atomic publication. An axiom, alias, forward reference
or merely isomorphic group cannot authorize even an unused literal.

After removing leading zeros, [the decoder](../src/natural.rs) represents
zero as the checked `Nat.zero` constant. It stores positive values up to the
32-bit unsigned maximum directly. If a decimal step overflows, it interns
the significant digits. The decoder and [arena](../src/term.rs) share one
immutable digit slice per distinct large value. Its arena slot identifies
the value, with a separate tag to distinguish slots from small numbers.
The checker never expands a literal into a chain of constructors.

The scoped checker infers the authenticated family constant as the type.
Lifting and substitution preserve the closed leaf. Comparing a literal with
an explicit chain of checked `Nat.succ` applications consumes one existing
constructor per step. Thus `2` equals `Nat.succ (Nat.succ Nat.zero)`.
Comparing an interned large value with a successor still gives an unsupported
result. [Authenticated closed Nat.ble](nat-ble.md) compares the actual digits,
not the slot numbers. General recursion over positive literals and primitive
arithmetic remain open.

## Checks

Run `cargo test --locked --test cli naturals::` for [stdin cases](../tests/cli/naturals.rs)
covering syntax, missing and forged groups, wrong types, canonical indices
and a 120,000-digit literal.

With the [pinned Lean distribution](../tests/fixtures/README.md) selected,
put its `bin` directory on `PATH` with `export PATH="$(lean --print-prefix)/bin:$PATH"`.
Run `bash scripts/check-naturals.sh` to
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

If you have the separate `mathlib-11086.ndjson` prefix, set `absolute_prefix`
to its absolute path. It isn't part of the [downloadable suite](performance.md#local-arena-replay).
The first test checks through the definitions at records 365 and 1462,
not just the `natVal` records at 352 and 1441. The second reports progress
through the supplied file, including the first unsupported record if any.

```sh
cargo test --release --locked --lib natural::mathlib_literal_declarations -- --ignored --exact < "$absolute_prefix"
echo "$absolute_prefix" | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

The progress test can pass even when the checker declines. In particular,
[recursor reduction](../src/kernel/product/conversion.rs) needs a constructor
view of its major argument. A compact positive literal doesn't provide one.
The earlier prefix observations and experimental successor reductions are
recorded in `61faa1a5388083e8221919538f86070d2e0d1b76:docs/naturals.md`.
Those experiments aren't release rules or a verification of Mathlib.
