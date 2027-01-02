# Checked closed Nat.ble (LEAN-70)

The shared checker's `whnf` tries `src/kernel/product/native.rs` on a
published `Node::Definition` before ordinary unfolding. This rule applies
only to closed `Nat.ble`, not to arbitrary recursors on positive literals.
The separate direct-recursion schemas of #38 do not justify `Nat.ble`.

## Authorization

After checking and publishing a safe definition, `check_records` resolves
candidates by canonical hierarchical components. These are not permissions.
The checker uses only
its own immutable declaration table, never an inductive overlay. It requires
the actual checked, monomorphic `Nat → Nat → Bool` body and two `Type` families
with no parameters, indices, K, eta or projections. It checks the ordered
constructors and their types, including `Nat.succ : Nat → Nat`, and matching
one-motive, two-minor recursor metadata with both rules. The Nat identities
must also match the arena's `CheckedNat` literal witness. This relies on
checked group publication, including verification of the rule RHSs, and
prior checking of all definition bodies and their dependencies.

With all native dispatch disabled, introduce distinct fresh `x y : Nat` and
require these **open** judgments in the same checker:

| Term | Required result |
| --- | --- |
| `ble zero y` | WHNF `Bool.true` |
| `ble (succ x) zero` | WHNF `Bool.false` |
| `ble (succ x) (succ y)` | definitionally equal to `ble x y` |

This checks the semantics of the actual body, `Nat.ble._f`,
`Nat.ble.match_1`, `Nat.brecOn` and their dependencies by ordinary conversion,
not by treating helper names as evidence. A different implementation must
prove the same equations. Stuck projections in the third equation need
conversion of their receivers, not syntactic WHNF identity. Authorization
lasts only for this checker. A failed guard falls back to ordinary reduction;
errors, including exhausted fuel, propagate.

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

- AC-1: `bash scripts/check-nat-ble.sh --fixtures` needs only the repository,
  Rust and pinned Lean `4b0b4e960f459d46bcc702df65fcda065cba602f` on `PATH`.
  It runs the deliverable release binary with an empty `PATH` and uses
  `structures::frozen_progress` in the same crate's release tests to check
  authorization and work. Before integration `bleFirst` declined at a positive
  natural recursor. The seven closed comparisons now reduce. The two examples
  `55297 ≤ 4294967296` and `1114113 ≤ 4294967296` took 5,506 and 5,508 visits
  respectively, each including 5,350 for authentication in its own declaration.
  The open-only export checks without invoking the shortcut.
- `cargo test --locked --test nat_ble` exercises the standalone Rust decimal
  operations, including wide and malformed inputs. `bash scripts/check-proof.sh`
  includes `decimal_comparison`: Kani checks comparison, both cancellation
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

## Integrated replay (LEAN-86)

AC-1: Run the pinned positive and adversarial fixtures above, then check the
supplied `target/operator-inputs/mathlib-11260.ndjson` (or pass its path as
the second argument). Use the same release binary and release tests at the
unchanged 100,000-unit bound, without staging `trial332`. Require both large
comparisons to return true with native authorization on the prefix itself,
and no native steps on forged definitions. The binary and progress report
must agree on complete verification or a first unsupported record strictly
after 11086. The report prints verified counts even when the gate fails;
`structures::frozen_progress` alone does not enforce progress. The historical
paired results below are not evidence of integrated success.
Test: `bash scripts/check-nat-ble.sh --integrated`

**Fixtures passed; AC-1 blocked on the prefix.** R-1968 ran `--integrated`
separately on each tree with Rust 1.100.0 and the pinned Lean release above.
The work counts below are from `ok.ndjson`, not Mathlib.

| Revision | Pinned fixtures | `55297 ≤ 4294967296` | `1114113 ≤ 4294967296` | Forged native steps | Gate exit |
| --- | --- | --- | --- | ---: | ---: |
| `a1f04045cbde68999bd524705b0ec94aa8a32945` | pass | true, 5506 | true, 5508 | 0 | 1 |
| `b4dc297e183be0479820e25c305cf2986777f748` | pass | true, 5506 | true, 5508 | 0 | 1 |
| `e052f3004f21b20615660fcdfa3eb2483fe5c957` | pass | true, 5506 | true, 5508 | 0 | 1 |

On each tree the release exited 0 for `ok`, `lazy`, `predecessor` and `open`.
All seven closed comparisons authenticated (`auth=true work=5350` each);
the open export took no native step. `forged`, `step`, `matcher`, `bad-rule`
and `wrong-result` exited 1 (invalid). `base`, `other`, `swapped-bool`,
`swapped-nat` and `over-budget` exited 2 (unsupported). The `ok` → `forged`
→ `ok` replay rejected the forgery (`auth=false work=24`) between successes.

All three gates then exited 1 because the 11,260-record input was absent.
The prefix release did not run, so there is no Mathlib release exit, verified
count, first stop or comparison trace for these runs. P-12488 specifies SHA-256
`511f5c32855249382ff5780dd6054d9bca3d7e2fe82601839ef5e6655ace5e1a`.

## Paired replay (AC-2)

Test: `bash scripts/check-nat-ble.sh --paired` with `trial332/` and
`mathlib-11260.ndjson` in `target/operator-inputs/`. This separate diagnostic
uses `scripts/stage-nat-ble.sh` to adapt the same reducer to `ce6c864f`'s
four-field literal and checker storage. It builds both arms in ignored
scratch directories with the same 100,000-unit limit.

**Externally blocked.** In R-1635 `--paired` exited before either arm ran:
both operator inputs were absent. Setup has not reported a VM replay for
`761e62bddbd2` (P-11288). Run the paired command on the provider snapshot
containing the mixed-successor fix. Record the baseline stop, authorization,
both comparisons (the first includes authorization), theorem work and next
stop. Neither the standalone counts nor Arena outcomes establish this result.

**Historical staged results only.** The staged baseline
exhausted it on `isValidChar_UInt32` at 11086 (413 declarations). With the
hook the theorem consumed 9,969 units; `55297 ≤ 4294967296` took 5,922
(including 5,709 for authorization) and `1114113 ≤ 4294967296` took 179.
Both returned true. Next stop: `Char.ofNatAux`, 11108, work budget, 415
declarations. The earlier `a990e938` integrated baseline stops on `natVal`
at 352 (25 declarations). These are prefix diagnostics, not full Mathlib
or Arena results, and do not imply the production checker reaches that prefix.
