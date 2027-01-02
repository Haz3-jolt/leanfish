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
The same predecessor operation supplies the field for positive literal iota.
[Authenticated closed Nat.ble](nat-ble.md) compares the actual digits of
both input literals and computed predecessors, not their slot numbers.

## How `Nat.rec` sees a positive literal

To compute `Nat.rec` on `5`, the [conversion engine](../src/kernel/product/conversion.rs)
only needs to see `Nat.succ 4`. After reducing the major argument, it checks
that the literal and recursor belong to the published Nat family. It exposes
`Nat.succ` at the empty universe instance with one field: `Nat.zero` for one,
otherwise the compact predecessor. Ordinary iota selects and instantiates the validated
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
field whose annotation Lean omits in the generated eliminator. See the
[checked constructor annotation rule](inductives.md) for validation.

## Replaying the change

Build `edc9e216` and `5f3533e4` separately with `cargo build --release --locked`.
Set `BASE` and `HEAD` to the two executables in that order, `ARCHIVE` to the
[frozen `cb9adefe` archive](performance.md#local-arena-replay) and `MATHLIB`
to the separate full Mathlib export. This comparison expects a new decision
between these specific revisions, not between arbitrary builds.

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
check_positive_nat_pair "$ARCHIVE" "$BASE" "$HEAD" "$MATHLIB"
```

On those 493 downloadable inputs, local valid accepts rose from 177 to 178
of 258 and rejections from 158 to 161 of 235 bad inputs. Declines fell from
158 to 154, with no losses, wrong verdicts or execution errors. Of the 75
former positive recursor stops, 43 reached the scoped product limit and 19
declined an expression. This isn't an official score or a full Mathlib result.

## Checks

Run `cargo test --locked --test cli naturals::` for [stdin cases](../tests/cli/naturals.rs)
covering syntax, missing and forged groups, wrong types, canonical indices
and a 120,000-digit literal. Run `cargo test --locked --lib local_predecessors`
for sharing and budget failure and `bash scripts/check-release.sh target/release/leanfish`
to check the [release binary](../CONTRIBUTING.md).

With the [pinned Lean distribution](../tests/fixtures/README.md) selected,
put its `bin` directory on `PATH` with `export PATH="$(lean --print-prefix)/bin:$PATH"`.
Run `bash scripts/check-naturals.sh` to
regenerate `tests/fixtures/naturals.ndjson` from `Naturals.lean`, probe the
scanner and empty environment, and compare zero, positive, dependent,
overapplied large and boundary cases. It also checks unequal indices, a
wrong type, bad branches, wrong results and forged rules. The default Lean
kernel accepts a literal behind an axiom named Nat or a renamed group with
binary successor; neither is sufficient here. These comparisons are test-only.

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

If you have the separate `mathlib-11086.ndjson` prefix, set `absolute_prefix`
to its absolute path. It isn't part of the [downloadable suite](performance.md#local-arena-replay).
The first test checks through the definitions at records 365 and 1462,
not just the `natVal` records at 352 and 1441. The second reports progress
through the supplied file, including the first unsupported record if any.

```sh
cargo test --release --locked --lib natural::mathlib_literal_declarations -- --ignored --exact < "$absolute_prefix"
echo "$absolute_prefix" | cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

The progress test can pass even when the checker declines. At
`61faa1a5388083e8221919538f86070d2e0d1b76`, the release checker couldn't
expose a successor for a compact positive literal. The prefix observations
and experimental reductions in that revision's `docs/naturals.md` predate
the checked rule above. Neither a probe nor a longer prefix verifies Mathlib.
