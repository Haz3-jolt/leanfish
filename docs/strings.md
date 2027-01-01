# String literal typing (LEAN-72, extending LEAN-25)

- AC-1: Require the checked prelude, preserve exact UTF-8, reject malformed
  payloads and never type byte arrays as text. Test: `cargo test --locked string`
- AC-2: Check the unmodified prefix including `"Lean"` at record 11210 and
  `AddMonoid.nsmul_zero._autoParam` at 11260, reporting the first stop if
  prerequisites are missing. Test: `cargo test --release --locked --lib mathlib_auto_param -- --ignored --nocapture < target/operator-inputs/mathlib-11260.ndjson`

## Rule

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
make terms of these two types equal. The decoder inserts `Expr::Text` only
for the distinguished string identity. There is **no** byte-array term,
`String.toByteArray` reduction, equality decision or UTF-8 computation rule.

`src/export/string/prelude.rs` accumulates evidence in the current arena.
Names select candidates via canonical name components, not export indices.
Only successfully published checked groups contribute; ordinary definitions
with those names do not. Constructor types use the recursive schema matcher
with explicit universe instances and binder slots, except for direct
inspection of the `UInt8` field and final string constructor. The dependencies are:

1. Checked polymorphic `Eq` with `refl`, `List` with `nil` and `cons`,
   `Array.mk : ∀ {α : Type u}, List α → Array α`, and the checked `UInt8`
   and `Char` families with `ofBitVec` and `mk` respectively.
2. `ByteArray : Type` with `ByteArray.mk : Array.{0} UInt8 → ByteArray`.
3. A checked safe `List.utf8Encode : List Char → ByteArray` whose body
   packages `List.flatMap String.utf8EncodeChar` via `Array.mk` and
   `ByteArray.mk`. Check the character encoder's signature, too.
4. `ByteArray.IsValidUTF8 : ByteArray → Prop` with precisely the introduction
   telescope `∀ {b} (s : List Char), b = List.utf8Encode s → ByteArray.IsValidUTF8 b`.
5. A distinct `String : Type` with exactly `String.ofByteArray :
   ∀ (b : ByteArray), ByteArray.IsValidUTF8 b → String`.

For `UInt8`, require earlier publication of `Nat` with `zero` and `succ`,
`Fin : Nat → Type` with `Fin.mk` and its `LT.lt` bound, and
`BitVec : Nat → Type` with `BitVec.ofFin : ∀ w, Fin (Nat.pow 2 w) → BitVec w`.
Only `UInt8.ofBitVec : BitVec 8 → UInt8` qualifies. The observer currently
recognizes 2 and 8 only as exact closed constructor chains over the checked
`Nat`. It never infers a width from a head name, an instance name or an
unreduced application. In particular the pinned `HPow.hPow` and `OfNat.ofNat`
forms still need checked normalization; the observer declines them as-is.

This is a **typing-only** interface. It does not establish arithmetic or
ordering semantics, the semantics of the character encoder or the relationship between
that implementation and Rust UTF-8. Those are not premises for treating a
literal as opaque data of an inhabited type: `List.nil` at `Char`, its
checked encoding and reflexivity supply a witness via the two constructors.
Do not expose the stored bytes through projection or conversion on this basis.
The scoped checker validates the type reference, including arity, and types
the closed literal only with its own arena's witness. Unsupported prerequisites
decline, including for unused literals. No identities survive `check_export`.

## Evidence and limits

`src/export/string/proofs.rs` uses Kani on the implementation. For one
arbitrary Unicode scalar, `scalar_and_typing` checks the UTF-8 width, prefix
and six-bit groups. For arbitrary inputs of length 0–4 bytes,
`hex_and_typing` checks acceptance against the lowercase hex predicate and
the numeric value and order of each byte. Both check conditional typing and
the exact selected identity, assuming distinct identities. This does not
prove JSON or UTF-8 decoding, arbitrary-length sequences, witness provenance,
conversion or kernel soundness.

`export::string::prelude::byte_domain` checks the production width predicate
on chains of length 0–9 with arbitrary monomorphic heads, base, expected
identities and `BitVec` availability. It requires exactly eight applications
of the right successor to the right zero under the registered family.
`export::string::prelude::string_constructor` checks the production final
constructor gate on a two-product model with arbitrary domain, predicate,
result and expected identities, binder index and validity availability.
Success requires the right three heads, `#0`, distinct string and byte-array
identities and a registered predicate. This assumes monomorphic heads in the
model and does not prove the preceding group checks or the full checker.

Run `bash scripts/check-proof.sh` independently of the Lean toolchain.
`byte_registration_requires_checked_bitvec_eight` checks registration for
eight and refuses sixteen, an open width, a wrong successor, a missing family
and a wrong bound. The fixture checks a renamed recursive `Nat` group through
the decoder but models subsequent checked signatures. Like
`authenticated_utf8_inference` and `checked_publication_is_atomic_and_environment_local`,
it does not demonstrate release reachability. The CLI
tests also check aliases, unsafe declarations and checked impostor groups.

`bash scripts/check-strings.sh --width` isolates the numeric prerequisite
from the later string declarations. `python3 scripts/string-width.py` runs
the Lean side alone. It exports `Init -- UInt8`, follows the `Fin` bound
through `HPow.hPow` and both numerals through `OfNat.ofNat`, and generates
single-record mutations under `target/`. The pinned Lean kernel accepts
the original, width 16, base 3, an `instOfNatNat` returning zero, and an
`instNatPowNat` using multiplication. It rejects a missing `instNatPowNat`.

The opt-in `checked_byte_export` regression requires `check_records` to
check all five well-typed streams through EOF in separate environments.
It inspects a test-only snapshot of the resulting prelude, not just the
presence of the declarations. Only the original may register `UInt8`;
only the original and the width mutation may register `BitVec`. The missing
instance must fail as an unknown constant. No witness is seeded. This is a
pending gate: the previous release probe stopped at `LT.lt` projection
**101** of the 1009-record export, before either registration. Resume with
the integrated kernel and checked Nat normalization, not a syntax fallback.

`bash scripts/check-strings.sh --typing` requires both the pinned Lean checker
and the release binary to accept `sampleText : String` in its exported
prelude and neither to accept a byte-array replacement. It also requires
the release checker to decline the wrong width at literal authentication.
The opt-in `checked_string_export` test calls `check_export` on that export,
Unicode variants, a malformed surrogate, byte confusion and renamed dependencies,
without constructing groups or witnesses. To run it separately after export:
`cargo test --release --locked --lib checked_string_export -- --ignored --nocapture < target/string-typing.ndjson`.

Run `bash scripts/check-strings.sh` with `lean`, `leanexport` and
`leanchecker-paranoid` from the
[pinned toolchain](../tests/fixtures/README.md) on `PATH`. It checks the
Lean scanner, builds the locked release and compares exports over stdin.
`Strings.lean` proves three byte equalities by `rfl`. The six records in
`tests/fixtures/string-literals.ndjson` are independent suffixes, each
reindexed to 7 after `identity.ndjson`, not a single stream. The script
compares them to the actual exported payloads. `BadStrings.lean` must fail
on Latin-1, composed versus decomposed text and a byte array used as text.

The current parser differential passes with Lean 4.38.0-rc1 (`4b0b4e9`).
Lean accepts `ForgedStrings.lean` in a `prelude` module: unsafe
aliases of `False` under the two literal type names allow literal proofs of
`False`. `--export-unsafe` and explicit roots retain the aliases. This is
why source acceptance is not authorization. `leanchecker-paranoid --from-export`
accepts the valid stream but rejects the forged proof of `impossible` with
unknown constant `String`. The checker passes `Array` (record 149) but
declines the valid stream at the `LT.lt` projection (record 221) and
the forged stream at the unsafe definition (record 19),
after checking `False` at record 17. Both stop before the literal. The
isolated tests exercise the gate directly.

## Replay and limitations

Local locked release stdin replay against `eef7546` on the `cb9adefe`
public archive: identical verdicts, 64/258 valid accepted, 69/235 invalid
rejected (41 invalid, 28 malformed), 360 declines, no wrong answers, losses
or errors. **No fully checked string gain.**

One decline diagnostic changes. In `bad-prelude/str-wrong-ctor-lit`, both
the base and the merge check the fieldless `String` with constructor
`String.empty` at record 65. Both decline `"abc"` at record 66, now as
`unchecked string prelude` rather than `expression`. The pinned Lean default
kernel accepts this export on replay. That does not establish the prelude
identity needed to type literals or reduce them to bytes.

The three renovation streams pass `Array` at record 149 for 161 and 162,
and 187 for 169. All pass `LT` at 216 but decline at the first
[projection](projections.md) in `LT.lt` at 221, before reaching a literal.
`bad-prelude/unsafe-string-false`
passes `False` at record 19 and stops at record 20 (definition safety).
Pinned `leanchecker-paranoid --from-export`
accepts 161 and rejects 162, 169 and the unsafe export.
With each literal isolated after identity:

| Case | Payloads | Result |
| --- | --- | --- |
| `161_stringToByteArray` | `aé`, `61c3a9` | Both decline; bytes agree in the conditional rule |
| `162_stringToByteArrayLatin1` | `aé`, `61e9` | Both decline; bytes differ |
| `169_byteArrayNotString` | `[171]` | Malformed array instead of hex string |
| `unsafe-string-false` | `x` | Declines without checked prelude |

In the pinned `--typing` replay, Lean accepts `sampleText : String := "aé"`
and rejects its equal-byte replacement with a `ByteArray`/`String` type
mismatch. Lean also accepts the export after changing the sole `natVal` 8
(the `UInt8` width) to 16. That acceptance cannot establish byte provenance.
The release binary first declines the valid stream at **184** (`proj`),
before `strVal` at 10292. Both `--typing` and the direct `check_export`
positive therefore remain failing gates, not evidence of release typing.

The staged Mathlib prefix first declines at **197** (`proj`), before 11210.
Beyond projections and numeric normalization, the release kernel still lacks
the applied `List Char` definition domain, dependent fields over earlier
values, and the small impredicative `IsValidUTF8` eliminator with no rules.
The observer cannot authorize those unchecked declarations. The following
diagnostic predates the stricter width gate and is not a result for it.

**Diagnostic only:** the operator's `trial332` (`ce6c864f`) stops at theorem
11086 (work budget) on the unchanged prefix, with or without this gate.
For an isolated input remove just the eight `thm`/`def` records from 11086
through 11209, retaining all expressions and adding no signatures. The
original trial declines at the original 11210 (`strVal`, now 11202). A
scratch adaptation with the prelude gate and a closed text leaf in the
trial's scoped checker accepts this isolated stream through the original
11260. Its first text payload is `[76, 101, 97, 110]`; substituting `aé😀`
with a trailing NUL gives `[97, 195, 169, 240, 159, 152, 128, 0]`. Switching
to the equal-byte `byteArrayVal`, or separately renaming the string
constructor, byte-array constructor, validity family or encoder, declines
at the first literal. None of this establishes release coverage.
Full unmodified replay, paired comparisons, CI and review remain required.
