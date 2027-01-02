# Checked string literals

- AC-1: Check literal and projected equality against pinned Lean, including
  escapes, malformed data, NUL, empty and unequal text. Test: `python3 scripts/check-strings.py target/release/leanfish`
- AC-2: Require checked prelude evidence, keep byte arrays separate and
  verify the bounded rules below. Test: `cargo test --locked strings && bash scripts/test-kani-concurrency.sh && bash scripts/check-proof.sh`
- AC-3: Require no lost decisions, wrong verdicts or errors on the frozen
  suite and full Mathlib at the same revisions. Test: [paired replay commands](#paired-replay)

## Acceptance boundary

In 3.2.0 `strVal` must be a JSON string. `read_line` checks raw UTF-8 and
Serde decodes escapes and surrogate pairs. The decoder checks the consecutive
expression index and requires evidence even for an unused literal. It interns
the full decoded UTF-8 byte vector under the first expression index in this
arena. There is no normalization, replacement character, NUL termination or
conversion through a platform encoding. Equal byte vectors share an identity;
different keys get different indices because expression indices never repeat.

`src/export/string.rs` resolves each name by its components in the current
stream. It matches **already published** inductive families and constructors,
including universe arguments, binder references, arities and structure flags.
It requires checked Nat, List, Array, UInt8 and UInt32 wrappers at the stated
widths, Char, ByteArray, Eq, ByteArray.IsValidUTF8 and String. In particular:

- `ByteArray.mk` takes `Array UInt8`. `ByteArray.IsValidUTF8.intro` requires
  a character list and an equality with its `List.utf8Encode` result.
- `String.ofByteArray` takes a byte array and a proof indexed by **that**
  array, returning `String : Type`. A checked namesake or fieldless family
  cannot authorize text.
- `String.utf8EncodeChar` must be a checked definition with the expected
  signature. The checked `List.utf8Encode` body must wrap the `List.flatMap`
  of that function over its argument in `Array.mk` and `ByteArray.mk`.
  The matcher does not establish the semantics of `flatMap`, the character
  encoder or transitive arithmetic. It does not evaluate them as intrinsics.

Only successful evidence is reused, in the same append-only arena and
declaration environment. Literals are closed leaves. The scoped checker
infers the authenticated monomorphic `String`. After ordinary receiver and
structure checks, projection zero of a text literal returns an internal
`ByteArray` value with the same byte key and a **different tag**. This models
the pinned kernel's `string_lit_bytes`; there is no rewrite by the spelling
`String.toByteArray`. A checked definition must unfold normally. Comparison
uses the tag and identity. Other literal projections and comparison against
constructor computations decline rather than treating a stuck term as
unequal. Exported `byteArrayVal` remains unsupported, not a string or an
input to the internal byte view. No production limit changes.

## Evidence

The differential script uses Lean `4b0b4e960f459d46bcc702df65fcda065cba602f`
(`v4.38.0-rc1`) on `PATH` and a locked release build. It exports
`Init -- String.toByteArray`, then constructs `Eq.refl` tests over the
exported declarations and runs the binary and `leanchecker-paranoid` on
identical input. This isolates the rule from unrelated `Char.ofNat` work.
It separately requires the checker to decline renamed prerequisites and a
well-typed encoder changed to return the empty array. The external checker
and the fixture generator are not used in acceptance.

`src/export/string/proofs.rs` checks three production steps with Kani:

- `constructor` varies the three referenced identities, proof argument,
  result universe arity, sort, constructor presence, field count, eta and
  projection flags in a bounded published String model (four covers).
- `scalar_and_typing` checks absence of evidence, the interner argument for
  one arbitrary Unicode scalar against UTF-8 width, prefix and six-bit groups,
  and propagation of the returned identity (four covers).
- `projection` checks conditional type selection and the exact owner, field,
  tag and identity for projection, assuming distinct authenticated families
  (five covers). `binder_cutoffs` also checks the leaf and its zero loose bound.

These are not proofs of JSON or UTF-8 decoding, arbitrary sequences, name
resolution, map interning, the entire schema or publication, or the full
conversion algorithm. The string and byte-literal primitive rules of the
pinned kernel are assumptions; no consistency theorem follows.

## Paired replay

Use separate locked release builds, the frozen archive and the identical
full `mathlib.ndjson`. For first stops, pipe
absolute paths into `cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture`.

```bash
set -eu
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"
test -s "$MATHLIB"
previous=2
for binary in "$BASE" "$HEAD"; do
    status=0
    timeout 300 env -i "$binary" < "$MATHLIB" > target/out 2> target/err || status=$?
    test ! -s target/out
    case $status in
        0) test ! -s target/err ;;
        2) test "$previous" = 2 && grep '^unsupported:' target/err || exit 1 ;;
        *) exit 1 ;;
    esac
    previous=$status
done
```

Local frozen `cb9adefe` archive SHA-256
`724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`:

| Baseline → same source plus strings | Good accepted | Bad rejected | Declined | Lost / wrong / errors |
| --- | ---: | ---: | ---: | ---: |
| `5f3533e419b503fafd61e8322ad76ef3fd63a5db` (#77) | 178 → 178 | 161 → 161 | 154 → 154 | 0 / 0 / 0 |
| Operator scratch #77 + LEAN-87/88 | 184 → 187 | 171 → 172 | 138 → 134 | 0 / 0 / 0 |

The scratch Rust archive SHA-256 is
`de55e513cc96928c2f221927217e2a838e537cd520b56cac8d480fb0c0a18700`.
The paired release binary SHA-256 values are
`4d50011dfe8a5d82c6c14d6514fefe8dbe46572fe81be14157d6cda014c17ecc`
and `cbd6047a82b086a0f0770655438e54573ae503cc2a8701efef4abeec1e5fb692`.
The four new decisions are the three `str-escape` equalities (BMP, short,
surrogate pair) and rejection of `str-nul`. The other nine first stops:

| Case | First decline with strings (1-based record) |
| --- | --- |
| `str-empty-type-lit`, `str-wrong-ctor-lit` | 34, 66: unchecked prelude, still at `strVal` |
| `str-lit-utf8`, `str-lit-utf8-bad` | 10324, 10317: theorem comparing text with `String.ofList` computation |
| `magma-list-deep-n21`, `magma-list-deep-n36` | 11420, 11419: opaque `String.Internal.append` |
| 161, 162 | 10301: `byteArrayVal` |
| 163 | 10448: byte array data projection during size computation |

Pinned Lean accepts both forged prelude examples. Its literal primitive
does not establish the constructor evidence required here, so those remain
declines. Lean accepts `str-lit-utf8`, 161 and 163, rejects `str-lit-utf8-bad`
and 162, and agrees on all four new decisions. The eight malformed string
cases already failed on the integrated baseline and are not gains.

The 19 direct `byteArrayVal` declines remain declines. Both scratch binaries
stop at `Lean.Syntax`, record 9824, after 362 declarations on the supplied
Mathlib prefix. This prefix is **not** a full Mathlib run. The scratch pair
does not replace independent replay of the refreshed provider revisions.
