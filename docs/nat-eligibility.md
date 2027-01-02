# Which Nat definitions qualify for native operations?

Even a function that always returns zero can have the type of multiplication.
The [eligibility check](../src/nat_eligibility.rs) looks for three specific
definitions by direct `Nat.rec` recursion. It does not implement
conversion, evaluate literals or compute an arithmetic result. The only
adapters are fixtures under `cfg(test)` and `cfg(kani)`. In particular,
`check_records` publishes checked definition bodies with their signatures.
The [direct recursion checker](recursive.md) checks the Nat equations.
`Recursor::Direct` is a marker; the [shared metadata](../src/term.rs)
separately retains checked rule bodies for conversion. The [literal checker](naturals.md) supplies
`CheckedNat` with the family, zero and successor IDs, not operation evidence.
There is no adapter binding these bodies to the canonical family roles and
checked equations needed by `CheckedDeclView`.
Do not use `Inductive::check_structure` as proof of recursor semantics.

## Contract and assumptions

`authenticate(&CheckedDeclView, NameId)` returns an opaque `ValidatedNatOp<'_>`
or `CheckError::Unsupported`. The descriptor borrows the exact immutable view;
a caller must check `matches(view, head)` before dispatch and use the descriptor's
`op()`, `nat()` and `result()` for that application only. Equal numeric IDs in
two exports do not suffice. Checking the operands in the same Nat family
and [computing a result](nat-mul-div.md) are separate obligations.
A decline gives no native step, not a
proof of invalidity. Ordinary checked conversion is independent.

Before enabling a production adapter the following obligations remain:

- Supply one stable export-local view over **already checked** safe,
  closed, monomorphic definitions. Resolve exact hierarchical names to unique
  canonical IDs and operation roles, including helpers. Do not expose pending,
  unsafe, circular, opaque or unverified definitions. Bind types, bodies,
  dependencies and family evidence to that same immutable snapshot.
- Supply the checked `Nat` family in
  `Type`, no parameters or indices, and its one-universe, one-motive, two-minor
  non-K recursor with the actual two checked equations (zero fields, one field).
  Supply the corresponding checked enumeration Bool with no fields.
  In `Family`, `first` and `second` are constructor declarations **resolved by
  canonical role** (`Nat.zero`, `Nat.succ` or `Bool.false`, `Bool.true`), not
  positional aliases for `ordered`. The latter is the group's actual constructor
  order. Group ownership, cardinality, flags and well-typedness must be verified
  before forming these restricted views.
- Project terms faithfully, with a bounded traversal, or decline. Prefix
  `Pi`, `Lam` and `App` each consume two subterms. Variables are de Bruijn
  indices. `Type` is `Sort 1`, `SortU` uses the sole recursor parameter;
  `RecU` and `RecOne` distinguish that level from the concrete level 1.
  Other constants have no universe arguments. No dropping casts, binders,
  arguments or unrecognized subtrees. Binder names/hints do not grant trust.

The validator checks both family signatures and constructor order where used,
the full dependent recursor type and both rule right-hand sides. Thus in the
supported fragment `rec z s zero = z` and `rec z s (succ n) = s n (rec z s n)`
with unchanged motive. The entire binary signature and lambda body must match:

- Addition recurses on the second operand. Start with the first operand `a`
  and replace the accumulated result `acc` with `succ acc` at each step.
- Multiplication also recurses on the second operand. Start at `zero` and
  step to `add acc a`. Recheck the addition helper at the referenced ID.
- Boolean equality (`Beq`) recurses on the first operand. Zero matches only
  zero. A successor never matches zero; for two successors compare predecessors.

Beq uses nested recursion and returns the actual ordered Bool IDs. Other
operators, including Lor, have **no** positive schema here. Neither a sampled
truth table nor an unfamiliar wrapper qualifies. In particular the ordinary
`Nat.brecOn` / `Nat.add._f` wrapper needs its own dependency proof. Extending
the enum alone changes no verdict.

## Evidence and limits

Run the [Rust tests](../src/nat_eligibility/tests.rs) and [bounded proofs](../src/nat_eligibility/proof.rs)
from the root after [setting up Kani](../CONTRIBUTING.md#choose-additional-checks):

```sh
cargo test --locked --lib nat_eligibility::
bash scripts/check-proof.sh
```

For the [differential check](../scripts/check-nat-eligibility.py), put the
[fixture toolchain](../tests/fixtures/README.md) on `PATH`, use Python 3.10
or newer and set `ARCHIVE` to the [frozen Arena archive](performance.md#local-arena-replay).

```sh
lean tests/fixtures/NatEligibility.lean
cargo build --release --locked
python3 scripts/check-nat-eligibility.py "$ARCHIVE" target/release/leanfish
```

Lean 4.38.0-rc1
(`4b0b4e960f459d46bcc702df65fcda065cba602f`) checked the fresh `Control`
definitions without native operation names. It proves addition and
multiplication by induction and all four Beq equations by reduction. The
well-typed zero function gives 0 instead of 4 at (2,2). The sampled function
agrees with Lor at (0,3) and (3,4) but differs at (1,0). The differential
re-exports the controls, replays them with `leanchecker` and compares the 19
prefix terms with `NatEligibility.txt`, the Rust fixture input. Only the
fixture adapter assigns the controls the corresponding primitive roles.
Neither that adapter nor Lean runs in the checker.

Kani 0.69.0 calls the actual `authenticate` on fixed, finite control terms:

- `addition_and_scope` (unwind 37): arbitrary 32-bit successor, recursor
  owner and requested head; exact Nat result and distinct-view isolation.
- `multiplication_dependency` (37): arbitrary helper ID, missing or present
  helper, direct addition or constant-zero body, and either rule order.
- `ordered_equality` (61): arbitrary 32-bit Bool constructor order IDs and
  zero/zero branch constant, with exact selected result identities.

Each harness requires both success and denial covers. Other syntax is fixed
(operation bodies of 21, 23 and 59 tokens; recursor type and rules of 25, 21
and 35 tokens). Separate Rust tests change each operation and Nat dependency
token in turn. These are not proofs of arbitrary input decoding, provider
invariants, native arithmetic correctness or end-to-end consistency.

### Local replay of four adversarial examples

At `6c5e312d`, all four `cb9adefe` examples fail with `invalid: product
type mismatch`. In `nat-lor-sampled`, [positive literal reduction](naturals.md)
lets Leanfish check `lorZero` on line 184 and reach `bad` on line 203.
It rejects `bad` by ordinary conversion, not native Lor authorization.

### Earlier results

At Leanfish `6e6ea8855f3a`, identical bytes went to
`leanchecker --from-export /dev/stdin` and the locked release binary.
All seven declaration records in the fresh Lean export
check, including both `Control.add` and `Control.forged`. Type checking does
not authorize native addition. The differential checks the declaration and
literal prefixes up to the first failing theorem, immediately before and
through that theorem, and the entire stream. All four operation definitions
check. The three rejections are `invalid: product type mismatch` during
ordinary checking, not decisions by the isolated validator. Checking the
swapped `Bool` group does not establish constructor roles for comparison.

Run the differential above at that revision to compare the four
`bad/bad-prelude` inputs from `cb9adefe`:

- Lean accepts `nat-add-native` and `forged-nat-mul-false`. Leanfish rejects
  `bad` on line 191 and `bad_eq` on line 164, respectively.
- Lean accepts `nat-lor-sampled`. Leanfish declines at `lorZero` on line 184
  because of a positive natural recursor. This isn't a rejection.
- Both reject `forged-bool-swapped-beq-false` at `bad_bool_eq` (line 184).

These are local comparisons, not an official score or a check of Mathlib.
For a broader comparison, use the [paired replay](performance.md#local-arena-replay).
