# Checking closed `Nat.ble` comparisons

How can the checker tell that `Nat.ble 55297 4294967296` returns `true`
without building billions of successors? Before unfolding a published
definition, `whnf` tries a [shortcut](../src/kernel/product/native.rs).
It applies only to closed `Nat.ble` calls. Ordinary `Nat.rec` on a
[positive literal](naturals.md) instead exposes one successor at a time.
The separate [direct-recursion
schemas](nat-eligibility.md) don't authorize this shortcut.

## Authorization

After checking and publishing a safe definition, `check_records` resolves
candidates by canonical hierarchical components. A name alone isn't enough.
The checker uses its own immutable declaration table, never an inductive
overlay. It requires
the actual checked, monomorphic `Nat → Nat → Bool` body and two `Type` families
with no parameters, indices, K, eta or projections. It checks the ordered
constructors and their types, including `Nat.succ : Nat → Nat`, and matching
one-motive, two-minor recursor metadata with both rules. The Nat identities
must also match the arena's `CheckedNat` literal witness. This relies on
checked group publication, including verification of the rule RHSs, and
prior checking of all definition bodies and their dependencies.

With all native dispatch disabled, introduce distinct fresh `x y : Nat` and
require these **open** judgments in the same checker:

- `ble zero y` must reduce to `Bool.true`.
- `ble (succ x) zero` must reduce to `Bool.false`.
- `ble (succ x) (succ y)` must be definitionally equal to `ble x y`.

This checks the semantics of the actual body, `Nat.ble._f`,
`Nat.ble.match_1`, `Nat.brecOn` and their dependencies by ordinary conversion,
not by treating helper names as evidence. A different implementation must
prove the same equations. Stuck projections in the third equation need
conversion of their receivers, not syntactic WHNF identity. Authorization
lasts only for this checker. A failed guard falls back to ordinary reduction;
errors, including exhausted fuel, propagate.

## Comparing the operands

Only saturated monomorphic calls with no loose variables qualify. After
authorization, inspect the left head first. Zero returns checked true without
normalizing the right; a successor against zero returns checked false without
normalizing its predecessor. Cancel pairs of explicit successors and repeat.
For a literal `n` on the left, seeing `n` right successors suffices: cancelling
them leaves `ble zero tail`. With `n` on the right, it takes `n + 1` left
successors to reach `ble (succ tail) zero`. Neither needs the tail. If this
count does not fit `usize`, or the successor chain ends sooner, use the full
decimal comparison instead. The count never drives literal expansion.

For a comparison requiring digits, ordinary WHNF stops at a typed literal
from that same Nat or exposes checked zero and successors.
For `Magnitude::Small` use the decimal representation of the
value; for `Interned` read the canonical digits from the arena or the
store-local predecessor pool and charge their length before copying.
Decimal carry accounts for each explicit successor. Canonical
decimal lengths decide unequal widths; at equal width the first differing
digit decides, with equality returning true. The result is the corresponding
checked Bool constructor. Normalization, authentication and digit work use
the existing budget. No proof or remaining declaration is skipped.

## Evidence and limits

- Run `bash scripts/check-nat-ble.sh --fixtures` with Rust and the
  [pinned Lean distribution](../tests/fixtures/README.md) on `PATH`.
  It runs the deliverable release binary with an empty `PATH` and uses
  `structures::frozen_progress` in the same crate's release tests to check
  authorization and work. It checks that seven closed comparisons reduce
  and that the open-only export checks without invoking the shortcut.
- `cargo test --locked --test nat_ble` exercises the standalone Rust decimal
  operations, including wide and malformed inputs. `bash scripts/check-proof.sh`
  includes [`decimal_comparison`](../src/kernel/product/native/ble.rs):
  Kani checks comparison, both cancellation
  thresholds and increment with carry on canonical one- or two-digit values
  (two covers).
  This does not prove arbitrary widths, allocation, or the adapter.
- `lean tests/fixtures/NatBle.lean` checks `determinesComparison` by induction
  for all naturals given the three equations. It does not certify the Rust
  conversion engine. The pinned differential test exports separate `rfl`
  proofs, including open equations, equality, carry and operands wider than
  `u64`. It checks forgery, each altered equation, a bad matcher, a bad recursor,
  swapped constructors, an incorrect result and cross-export isolation.
  After native refusal, ordinary reduction rejects the altered step but
  reaches the scoped product limit for the two altered base equations and
  swapped Bool names. These declines are not rejections. `blePredecessor`
  compares a large predecessor produced by checked `Nat.rec` with a smaller
  input literal. Pinned Lean accepts the Nat constructor-name
  swap; the checker declines at literal typing. The lazy fixtures check both
  base equations with an unused closed positive recursor. After cancelling
  two matching successor heads, `bleLazyStep` ignores a 100,001-digit right
  literal. `bleMixedRight` avoids a positive recursor after cancelling a
  literal one. `bleMixedSteps` and `bleMixedLeft` ignore oversized tails in
  both directions; `bleMixedEqual` and `bleMixedShort` require inspecting
  the tail. When needed by `bleFirst`, the same oversized literal still
  exhausts the shared checker's existing product budget.
  Lean output is only a test oracle.

## Historical paired replay

This experiment used a staged checker, not the release binary. To repeat
it at `fa80b507c222ce9708b5f8f7c69b710e69df5e5d`, put an archive of
`ce6c864fd59eea130f8c9cf341b234bf2aea7ee9` unpacked as `trial332/` and the
first 11,260 lines of the Mathlib export as `mathlib-11260.ndjson` under
`target/operator-inputs/`. These are separate inputs, not part of the
[downloadable suite](performance.md#local-arena-replay). Run
`bash scripts/check-nat-ble.sh --paired` with Rust 1.100.0. The
[staging script](../scripts/stage-nat-ble.sh) adapts the shortcut to the
older literal representation. Both builds use the same 100,000-unit limit.

The baseline checked 413 declarations before exhausting the budget at
record 11,086, `isValidChar_UInt32`. With the shortcut the theorem used
9,969 units. `55297 ≤ 4294967296` used 5,922 (including 5,709 for
authorization) and `1114113 ≤ 4294967296` used 179. Both returned true.
The modified checker exhausted the budget at record 11,108 after checking
415 declarations. Neither finished the prefix. This isn't a Mathlib
verification, a measure of release progress or an Arena score.
