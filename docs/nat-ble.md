# Checked closed Nat.ble (LEAN-70)

**Trial only.** `eef7546` has neither typed natural nodes nor the shared
constant-conversion loop. Its release acceptance is unchanged. Run
`bash scripts/stage-nat-ble.sh` to print the path to a fresh, ignored
`ce6c864f` scratch checker with `src/kernel/product/native.rs` and its
WHNF hook. The patch in the script is the integration surface, not a
replacement checker. Production integration still needs the shared checker
and typed literals after #53 → #54 → #55. The separate direct-recursion
schemas of #38 do not justify `Nat.ble`.

## Authorization

The decoder resolves candidates by canonical hierarchical components after
checking a safe definition. These are not permissions. The checker uses only
its own immutable declaration table, never an inductive overlay. It requires
the actual checked, monomorphic `Nat → Nat → Bool` body and two `Type` families
with no parameters, indices, K, eta or projections. It checks the ordered
constructors and their types, including `Nat.succ : Nat → Nat`, and matching
one-motive, two-minor recursor metadata with both rules. This relies on the
trial's checked group publication, including verification of the rule RHSs,
and its prior checking of all definition bodies and their dependencies.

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

Only saturated monomorphic calls with no loose variables qualify. Ordinary
WHNF stops at a typed literal from that same Nat or exposes checked zero and
successors. Decimal carry accounts for each explicit successor. Canonical
decimal lengths decide unequal widths; at equal width the first differing
digit decides, with equality returning true. The result is the corresponding
checked Bool constructor. Normalization, authentication and digit work use
the existing budget. No proof or remaining declaration is skipped.

## Evidence and limits

- `cargo test --locked --test nat_ble` exercises the standalone Rust decimal
  operations, including wide and malformed inputs. `bash scripts/check-proof.sh`
  includes `decimal_comparison`: Kani checks comparison and increment with
  carry for every pair of canonical one- or two-digit values (two covers).
  This does not prove arbitrary widths, allocation, or the adapter.
- `lean tests/fixtures/NatBle.lean` checks `determinesComparison` by induction
  for all naturals given the three equations. It does not certify the Rust
  conversion engine. The pinned differential test exports separate `rfl`
  proofs, including open equations, equality, carry and operands wider than
  `u64`. It runs the scratch release binary with an empty `PATH` and checks
  forgery, each altered equation, a bad matcher, a bad recursor,
  swapped constructors, an incorrect result and cross-export isolation.
  Some bad streams exhaust ordinary conversion after native refusal; this
  is not a rejection. Pinned Lean accepts the Nat constructor-name swap;
  the trial declines at literal typing. Lean output is only a test oracle.

## Paired replay (AC-2)

Use Lean `4b0b4e960f459d46bcc702df65fcda065cba602f` on `PATH`, with `trial332/`
and `mathlib-11260.ndjson` in `target/operator-inputs/`. The script uses
separate release target directories and the same 100,000-unit limit. Baseline
exhausted it on `isValidChar_UInt32` at 11086 (413 declarations). With the
hook the theorem consumed 9,969 units; `55297 ≤ 4294967296` took 5,922
(including 5,709 for authorization) and `1114113 ≤ 4294967296` took 179.
Both returned true. Next stop: `Char.ofNatAux`, 11108, work budget, 415
declarations. The earlier `a990e938` integrated baseline stops on `natVal`
at 352 (25 declarations). These are prefix diagnostics, not full Mathlib
or Arena results. Test: `bash scripts/check-nat-ble.sh`
