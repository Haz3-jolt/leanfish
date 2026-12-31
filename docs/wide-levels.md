# Wide universe scopes

- AC-1: Distinguish all 128 slots, distribute `imax` over `max`, preserve
  simultaneous substitution and decline resource exhaustion. Test: `cargo test --locked --lib level::tests`
- AC-2: Compare the same valid and invalid streams with Lean and check the
  [atom proofs](soundness.md#wide_parameter_rules). Test: `bash scripts/check-wide.sh "$archive" && bash scripts/check-proof.sh`
- AC-3: Require CI, independent review and operator pairing on the integrated
  revision for cb9adefe and full Mathlib, with no wrong or lost decisions or
  new errors. The public subset alone cannot close this gate.
  Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"`

## Representation

In a diagnostic reconstruction of the 498 level nodes of cb9adefe
`good/perf/level-max-imax.ndjson`, each final maximum has 200 atoms:
50 singleton guards and 150 pairs. Across the memoized forms, 3,344 guards
have one bit and 8,140 have two. Sparse sorted slots would save raw payload
here but need canonical union, subset checks and charging for variable-length
guards on deeper `imax` inputs. A fixed `u128` uses two 64-bit words per mask,
including for small scopes, but keeps guard operations constant-size and
the existing 4,000,000-unit normalization budget unchanged.

`Scope::new` checks the length **before** shifting. Both the guard and
variable use the same width. Slot 64 cannot wrap to slot 0: e.g. with
`u99 = 2, u64 = 0, u0 = 1`, `imax u99 u64` must be zero, not two.
Instantiation passes whole normal forms, not newly numbered bits.

## Differential replay

Use the [fixture toolchain](../tests/fixtures/README.md) with `lean` on `PATH`.
The script checks its revision, sets `LEANFISH_TEST_BIN` to the locked release
and `LEANFISH_TEST_LEANCHECKER` to the same toolchain's `leanchecker`. It runs
`wide::wide_universe_domains` on identical synthetic 3.2.0 bytes and checks the
number of Lean verdicts so a Rust-only run cannot pass as a differential.
Lean is not a production dependency.

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
bash scripts/check-wide.sh "$archive"
```

On integrated `2156d80031d0333ead06cf01234957b2d668b567`, Lean v4.38.0-rc1
(`4b0b4e960f459d46bcc702df65fcda065cba602f`) accepted 5 and rejected 9
of the 14 synthetic streams. The locked release accepted 3, rejected 8 and
declined 3. Every decision agreed. Both checkers accept a 65-slot
identity and the 100-slot distribution of `imax (max u63 u65) (max u64 u99)`.
Both reject seven theorem mismatches or unbound parameters. A separate
100-slot identity definition checks with the distributed codomain; both
reject replacing `imax` with `max` there. Lean accepts 129 slots;
Rust declines. Before checked constant lookup, both references declined.

With checked constants, both checkers accept the 100-slot theorem reference
with identity arguments and reject swapping slots 64 and 65. This brings the
Rust totals to 4 acceptances, 9 rejections and 1 decline. The Rust unit test
compares the corresponding substitutions through `Scope::with_arguments`
against explicit level expressions.

Separately, both accepted the frozen `good/perf/level-max-imax.ndjson`
definition and rejected the first `imax` → `max` mutation with a type mismatch.

The earlier independent comparison (P-1260, `5934ef7a8309` vs `ed0932c51d12`)
reported 29 acceptances, 19 rejections and 445 declines across 493 streams,
with no wrong or lost decisions or errors. Mathlib declined on expression
support and nine large valid cases were unmeasured. Per P-1266, refresh and
remeasure Arena and full Mathlib before attributing any gain to this revision.
