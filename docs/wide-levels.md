# Wide universe scopes

- AC-1: Distinguish all 128 slots, distribute `imax` over `max`, preserve
  simultaneous substitution and decline resource exhaustion. Test: `cargo test --locked --lib level::tests`
- AC-2: Compare the same valid and invalid streams with Lean and check the
  [atom proofs](soundness.md#wide_parameter_rules). Test: `LEANFISH_TEST_LEANCHECKER=leanchecker cargo test --locked --test cli wide && bash scripts/check-proof.sh`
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

Use `leanchecker` from Lean v4.38.0-rc1 (4b0b4e96), not a production dependency.
The opt-in test feeds the same synthetic 3.2.0 bytes to the Rust CLI and
`leanchecker --from-export /dev/stdin`. Each verdict is asserted independently.

```sh
cargo build --locked --release
head=${CARGO_TARGET_DIR:-target}/release/leanfish
LEANFISH_TEST_BIN="$head" LEANFISH_TEST_LEANCHECKER=leanchecker \
  cargo test --locked --test cli wide::wide_universe_domains -- --exact
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
tar xOf "$archive" good/perf/level-max-imax.ndjson | "$head"
tar xOf "$archive" good/perf/level-max-imax.ndjson | leanchecker --from-export /dev/stdin
```

On the author checkout based on `a27137ea`, both checkers accept a 65-slot
identity and the 100-slot distribution of `imax (max u63 u65) (max u64 u99)`.
Both reject seven mismatches or unbound parameters. Lean accepts 129 slots;
Rust declines. Referencing the same theorem with identity arguments succeeds
in Lean, while swapping slots 64 and 65 fails. Both references decline here
before constant lookup. The Rust unit test checks the two corresponding
substitutions internally against explicit level expressions.

The original frozen **definition** passes Lean but still declines with
`unsupported: declaration` before scope construction on this base. As a
separate diagnostic, use the two sort roots (299, 498) as the domain and
lambda annotation of the extra binder around the identity fixture, retaining
the level DAG and parameter order. Lean and this release accept that theorem
and reject replacing the first `imax` with `max`; the base declines both.
This is not an Arena gain. Local paired replay of 493 public streams found
eight unchanged rejections and 485 unchanged declines. Full Mathlib and the
integrated definition verdict require a fresh independent run.
