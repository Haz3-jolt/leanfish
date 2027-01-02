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
- `String.utf8EncodeChar : Char → List UInt8` must match the direct body
  in `src/export/string/encoder.rs`: the lambda, `let v := c.val.toNat`,
  the three `ite` tests at 127, 2047 and 65535, and the four byte lists.
  This includes the operand order, instances, numerals and references to
  the bound value. `List.utf8Encode` must wrap the `List.flatMap` of that
  function over its argument in `Array.mk` and `ByteArray.mk`. Both bodies
  are mandatory. This checks structure, not equivalence: it neither evaluates
  the encoder nor authenticates transitive arithmetic or `flatMap` bodies.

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
Both Lean and the checker accept the declaration prefix with the character
encoder changed to `fun _ => List.nil UInt8` or the four-byte lead offset
changed from 240 to 241, leaving `List.utf8Encode` intact. With either
forgery the checker must decline both empty and nonempty literals. It also
declines renamed prerequisites and a wrapper returning the empty array.
The external checker and the fixture generator are not used in acceptance.

`src/export/string/proofs.rs` checks four production steps with Kani:

- `constructor` varies the three referenced identities, proof argument,
  result universe arity, sort, constructor presence, field count, eta and
  projection flags in a bounded published String model (four covers).
- `encoder` checks the production definition guard against an absent body
  and a constant-list application, including `List.nil UInt8`. A separate
  `let xs : List UInt8 := List.nil UInt8; xs` model checks the matcher on
  varying element and constructor identities and binder index (four covers).
  The positive full body and internal byte offset are differential tests,
  not a proof of the entire encoder schema.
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

### Replay status

**AC-3 remains open.** Factory must first publish the refreshed head on
the landed LEAN-87/88 base. Record both published commit IDs and replay
those exact builds independently on all 493 cases and full Mathlib. Neither
the earlier operator pair nor the local comparison below establishes that
result. The frozen `cb9adefe` archive SHA-256 is
`724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`.

| Baseline → same source plus strings | Good accepted | Bad rejected | Declined | Lost / wrong / errors |
| --- | ---: | ---: | ---: | ---: |
| Operator, before encoder fix and without LEAN-87 | 178 → 178 | 161 → 161 | 154 → 154 | 0 / 0 / 0 |
| Local LEAN-87/88 + corrected strings (preliminary) | 184 → 187 | 171 → 172 | 138 → 134 | 0 / 0 / 0 |

Operator P-13826 compared `6a2839ef0a02a8b011f569367773ff3b771bf889`
with `d9e9792219903fb1b8ecd1705b618ed555894872`. Changing 21 expression
declines into other declines gained no decisions. Full Mathlib declined
on both at nested inductive recursors.

The local R-1984 comparison used `765f41b21b20fc0590a280b2523acd3d6d3272a6`
(includes LEAN-88) and the same source plus the LEAN-89 Rust changes
from `d9e9792219903fb1b8ecd1705b618ed555894872` and this encoder fix.
The locked release binary SHA-256 values are
`4d50011dfe8a5d82c6c14d6514fefe8dbe46572fe81be14157d6cda014c17ecc`
and `3f264c7cf54de0f3d207fe526b1e5802b916e8ca8c9f3264ac886ce2c88b6673`.
Full Mathlib was unavailable locally. The four new decisions in this
comparison are the three `str-escape` equalities (BMP, short,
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

All 19 direct `byteArrayVal` cases still decline at the same record.
The two additional byte-literal stops (161 and 162) are downstream of
`strVal`, not new decisions. No byte array literal support is claimed.
