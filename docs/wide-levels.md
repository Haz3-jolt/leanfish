# Wide universe scopes

The checker can distinguish 128 universe parameters in a declaration,
including parameters on opposite sides of a machine word. It declines
larger scopes instead of aliasing two slots. See the [atom proofs](soundness.md#wide_parameter_rules)
and `cargo test --locked --lib level::tests`.

## Representation

Maximums of many guarded levels can have very sparse guards. Storing only
the occupied slots could save space but would make union, subset tests
and work accounting depend on guard length. A fixed `u128` uses two
64-bit words even for small scopes but keeps those operations constant-size.
The normalization budget is [separate](soundness.md#universes-in-srclevelrs).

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
Lean is not a production dependency. With `ARCHIVE` set to the
[frozen public archive](performance.md#local-arena-replay), run:

```sh
bash scripts/check-wide.sh "$ARCHIVE"
```

At `eef75463ee4932f5950d07bb4b23786732f87c82`, Lean 4.38.0-rc1 accepted
5 and rejected 9 of the 14 synthetic streams. The locked Rust release
accepted 4, rejected 9 and declined the 129-slot case, which Lean accepts.
Both checkers accept the 100-slot theorem reference with identity arguments
and reject swapping slots 64 and 65. The Rust unit test compares the
corresponding substitutions through `Scope::with_arguments` against
explicit level expressions.

Separately, both accepted the frozen `good/perf/level-max-imax.ndjson`
definition and rejected the first `imax` → `max` mutation with a type mismatch.
