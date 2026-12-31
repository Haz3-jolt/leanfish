# String and byte literals: prerequisite only

- AC-1: Distinguish Unicode strings from arbitrary bytes, reject malformed
  payloads and never authorize either by spelling. Test: `cargo test --locked string`
- AC-2: Compare positive and adversarial examples with pinned Lean and prove
  the conditional byte and typing rules. Test: `bash scripts/check-strings.sh && bash scripts/check-proof.sh`
- AC-3: Require no wrong answers, lost decisions or errors on paired public
  and Mathlib inputs at the integrated revision. The public command alone
  cannot close this gate. Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"` and independent paired full Mathlib replay, CI and review

## Rule and handoff

The 3.2.0 decoder requires a JSON string for both fields. `read_line` and
Serde handle UTF-8, escapes and surrogate pairs. `strVal` preserves the
decoded Rust `String` without normalization or a trailing terminator.
`byteArrayVal` requires an even number of lowercase ASCII hex digits after
unescaping, including zero digits. Each pair denotes one byte, high nibble
first. These bytes need not be UTF-8. Nonconsecutive expression indices and
malformed payloads are errors, including after a complete theorem.

In `src/export/string.rs`, `Literal::infer` takes an optional private-field
`CheckedPrelude`, following LEAN-17's witness interface. Given the witness,
the result carries the corresponding type identity and exact payload:
UTF-8 bytes for text, unchanged bytes for a byte array. Equal bytes do not
make terms of these two types equal. Only tests and proofs construct the
witness. The decoder passes `None` and declines even unused valid literals;
it inserts no expression. There is no `String.toByteArray` reduction.

Integration requires the shared environment to supply **distinct, checked,
safe** `String` and `ByteArray` identities in the current declaration prefix,
with the distinguished prelude definitions, not just well-formed references
or declarations with those names. Before using the UTF-8 payload as a
projection result, also check the projection's identity, type and semantics
against that same prelude. Base `df458343660e` checks prior references,
one-field structures, indexed equality and direct recursion but does not establish
these identities. `checked_definitions_do_not_authorize_literals`
checks that defining either name as `Prop : Type` succeeds and that the
corresponding literal still declines.

## Evidence and limits

`src/export/string/proofs.rs` uses Kani on the implementation. For one
arbitrary Unicode scalar, `scalar_and_typing` checks the UTF-8 width, prefix
and six-bit groups. For arbitrary inputs of length 0–4 bytes,
`hex_and_typing` checks acceptance against the lowercase hex predicate and
the numeric value and order of each byte. Both check conditional typing and
the exact selected identity, assuming distinct identities. This does not
prove JSON or UTF-8 decoding, arbitrary-length sequences, witness provenance,
conversion or kernel soundness.

Run `bash scripts/check-strings.sh` with `lean` and `leanexport` from the
[pinned toolchain](../tests/fixtures/README.md) on `PATH`. It checks the
Lean scanner, builds the locked release and compares exports over stdin.
`Strings.lean` proves three byte equalities by `rfl`. The six records in
`tests/fixtures/string-literals.ndjson` are independent suffixes, each
reindexed to 7 after `identity.ndjson`, not a single stream. The script
compares them to the actual exported payloads. `BadStrings.lean` must fail
on Latin-1, composed versus decomposed text and a byte array used as text.

Lean 4.38.0-rc1 accepts `ForgedStrings.lean` in a `prelude` module: unsafe
aliases of `False` under the two literal type names allow literal proofs of
`False`. `--export-unsafe` and explicit roots retain the aliases. This is
why source acceptance is not authorization. `leanchecker-paranoid --from-export`
accepts the valid stream but rejects the forged proof of `impossible` with
unknown constant `String`. On this base the complete valid
and forged streams both decline at `inductive` (records 149 and 17 respectively),
before the literal. The isolated tests exercise the gate directly.

## Frozen comparison

Local locked release stdin replay against `df458343660e` on the `cb9adefe`
public archive: identical outcomes, 35/258 valid accepted, 45/235 invalid
rejected (22 invalid, 23 malformed), 413 declines, no wrong answers, losses
or errors. Relative to `4e0c09972c29`, the base's indexed equality rule
accepts `040_KEq` and `043_eqType` and rejects `043_LEqNoK`, matching Lean.
**No fully checked string gain.** The three renovation streams pass `Eq`
at record 60 but decline at `Array` (structure formation or field) at record
149 for 161 and 162, and 187 for 169. `bad-prelude/unsafe-string-false`
stops on record 19 (group size). Pinned `leanchecker-paranoid --from-export`
accepts 161 and rejects 162, 169 and the unsafe export.
With each literal isolated after identity:

| Case | Payloads | Result |
| --- | --- | --- |
| `161_stringToByteArray` | `aé`, `61c3a9` | Both decline; bytes agree in the conditional rule |
| `162_stringToByteArrayLatin1` | `aé`, `61e9` | Both decline; bytes differ |
| `169_byteArrayNotString` | `[171]` | Malformed array instead of hex string |
| `unsafe-string-false` | `x` | Declines without checked prelude |

The mounted archive omits Mathlib. Record 11210 (`strVal`, as reported)
was not replayed locally. Each refreshed draft requires independent paired
public and full Mathlib results, CI and review for that exact revision.
