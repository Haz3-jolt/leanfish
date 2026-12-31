# Natural literals: prerequisite only

- AC-1: Only nonempty decimal strings decode as `natVal`. Preserve exact
  values, require a checked type and leave other literal kinds unsupported.
  Test: `cargo test --locked natural`
- AC-2: Compare small constructor forms, adjacent large values, wrong types,
  malformed records, missing and forged declarations against the independent
  Lean cases below. Test: `tests/fixtures/NaturalChecks.lean`, `tests/fixtures/BadNaturals.lean`, `src/export/natural/tests.rs`, `tests/cli/naturals.rs`

Lean 4.38.0-rc1's `LeanExport.Scan.scanQuotedNat` accepts leading zeros and
escaped digits after JSON string decoding, but not JSON numbers. In
`src/export/natural.rs`, `Natural` borrows a canonical slice of ASCII digits,
keeping one zero for an all-zero value. Parsing is linear in input length;
there is no integer conversion or expansion to successor terms.

`Natural::infer` requires a `CheckedNat` identity. Only the isolated tests
and proof construct that private witness. The decoder supplies `None` and
declines **even unused** literals after validating the index and decimal.
It does not add an expression, register a declaration or infer a type from
an exported name. Integration requires LEAN-12's shared environment and
LEAN-18's checked, distinguished Nat group, including zero and successor.
Structural validation alone is insufficient. Equality here is exact
identity and digit equality, not kernel conversion. Only the fixture test
counts already present successor applications; there is no reduction rule.

`bash scripts/check-proof.sh` runs `export::natural::decimal_and_typing`.
For all byte sequences of length 0 through 4, Kani checks the digit
predicate, nonempty canonical representation, numeric preservation against
a bounded `u16` calculation, and inference iff a witness is supplied, with
its exact identity. All four covers passed. This does not prove JSON
decoding, unbounded parsing, the identity's provenance or kernel soundness.

## Pinned differential and release stdin

Use the [pinned toolchain](../tests/fixtures/README.md) with `lean` and
`leanexport` on PATH. `nat_lit` bypasses `OfNat`. Lean checks zero, one and
two against constructors by `rfl`, and the successor of 2^128 against the
next literal. The negative source must fail with one kernel declaration
type mismatch and two unequal `rfl` goals. `NaturalChecks.lean` also probes
the pinned scanner and `Environment.addDeclCore`: a missing Nat is unknown,
but the kernel accepts a literal declaration after a forged `axiom Nat : Prop`
in a fresh environment. This is **not** sufficient for leanfish.

```bash
set -eu
mkdir -p target
lean -R tests/fixtures -o target/Naturals.olean tests/fixtures/Naturals.lean
LEAN_PATH=target leanexport Naturals -- rawZero rawOne rawTwo rawBig rawNext ctorZero ctorOne ctorTwo > target/naturals.ndjson
cmp tests/fixtures/naturals.ndjson target/naturals.ndjson
lean tests/fixtures/NaturalChecks.lean
if lean tests/fixtures/BadNaturals.lean >target/bad-naturals.log 2>&1; then exit 1; fi
grep -F "error: (kernel) declaration type mismatch, 'badType'" target/bad-naturals.log
test "$(grep -c 'error: Type mismatch' target/bad-naturals.log)" = 2
cargo build --release --locked
binary="${CARGO_TARGET_DIR:-target}/release/leanfish"
LEANFISH_TEST_BIN="$binary" cargo test --locked --test cli naturals
if "$binary" < target/naturals.ndjson; then exit 1; else test $? = 2; fi
```

On `a27137ea` plus this patch the unmodified export stops at the first
`const` (record 7), before Nat. CLI tests additionally reindex each of the
five literal payloads after a valid theorem to reach the gate. Neither run
verifies a Nat declaration. The reported Mathlib record 352 (`natVal` string
`"0"`) has the same payload as the fixture's first literal; the full stream
was not available locally. Do not count the fixture as a Mathlib replay.

Local paired locked release stdin runs with `scripts/check-arena.py` on the
frozen `cb9adefe` public archive, base `a27137ea` vs this patch, gave identical
results: 0/258 valid accepted, 8/235 invalid rejected (5 invalid, 3 malformed),
485 declines, no wrong answers, losses or errors. Published-head paired
public and full Mathlib runs, independent review and CI remain required.
