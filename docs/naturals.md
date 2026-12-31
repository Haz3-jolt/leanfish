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
verifies a Nat declaration.

## AC-3: isolated Mathlib record check

Set `MATHLIB` to the operator's unmodified, uncompressed full Mathlib NDJSON
for Arena `cb9adefe`, **not** the downloadable public suite. From the checkout
under review, record the revision and the output of this one test:

```bash
git rev-parse HEAD
cargo test --locked --release --lib export::natural::tests::mathlib_record_352 \
  -- --exact --ignored --nocapture < "$MATHLIB"
```

The test counts consecutive zero-based `ie` entries in records 1–351 and
requires no earlier `natVal`. It decodes the original record 352 through
`Line::NatVal`, checks `ie` against that count, requires the string `"0"`
and `Natural(b"0")`, and checks that inference without a witness declines.
This bypasses earlier unsupported terms **only in the test**. A pass is
decoder evidence, not a verified declaration or a complete decision.

**Pending operator evidence (P-575):** the full stream is not mounted in
R-117. On `cdbaeef6db02` plus the test patch, `fixture_first_zero` passed
on the independent Lean fixture (record 53, `ie=36`); the record-352 test
rejects that fixture because a natural occurs earlier. Neither result
establishes the Mathlib index or a passing Mathlib decode.

## Paired outcomes

P-464 compared `a27137ea968c` and `4c180f7836bf` on frozen `cb9adefe`:
both accepted 0/258 valid inputs, rejected 8/235 invalid inputs and declined
485, with no wrong answers, lost decisions or errors. Nine omitted valid
inputs remain unassessed. Both full Mathlib runs declined on `expression`,
not `unchecked natural type`; this does not show that record 352 was reached.

P-591 compared the newer base `f12a9b2ba103` with the old head
`4c180f7836bf` and reported 39 lost decisions. After the provider merged
that base, `scripts/check-arena.py` compared locked release builds of
`f12a9b2ba103` and `cdbaeef6db02` plus this test patch locally (P-598).
All 493 public outcomes matched: 28 valid accepts, 19 invalid rejects
(15 invalid, 4 malformed), 446 declines, no losses, wrong answers or errors.
No new declarations or decisions are credited to literals. Published-head
paired public and full Mathlib runs, independent review and CI remain required.
