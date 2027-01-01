# Bounded closed natural powers

**No production acceptance change on `eef7546`.** Its product checker has no
checked definition bodies, literal nodes or WHNF dispatcher. The module in
`src/kernel/product/power.rs` is built for tests and Kani. The replay script
builds `power/adapter.rs` and `power/replay.rs` in a temporary copy of the
`ce6c864f` checker. This is an integration test, not a release checker.

## Eligibility

`PowerNames` uses canonical names only to locate candidates after definition
checking. The adapter requires a fully applied monomorphic definition and
two closed arguments reducing to checked literals in the same Nat family.
It relies on the decoder's checked Nat type and ordered zero/successor
constructors, canonical decimal digits, and the checker's immutable published
declarations. No in-progress family table or cross-export witness is used.

All three operations must be transparent checked definitions with exactly
`Nat → Nat → Nat`. With two fresh Nat variables `a, n`, ordinary conversion
must verify all six equations, with **all native reductions disabled**:

| Operation | At zero | At `succ n` |
| --- | --- | --- |
| `add a` | `a` | `succ (add a n)` |
| `mul a` | `zero` | `add (mul a n) a` |
| `pow a` | `succ zero` | `mul (pow a n) a` |

This checks the behavior of the actual `brecOn`, `_f`, matching, projection
and helper dependencies rather than assuming a direct `Nat.rec` body or
sampling closed applications. By substitution and induction on the second
operand these equations determine addition, then multiplication, then power
on numerals. This argument assumes sound ordinary conversion, including the
underlying checked recursor equations; it is not an end-to-end Kani proof.
An ineligible operation gives no native step. Ordinary conversion retains its
work and depth limits; errors propagate. No authorization is cached.

## Bounds and proof

The input to the arithmetic guard is two `u64`s. Decimal parsing borrows at
most 20 canonical bytes per operand. Exponents ≥ 64 decline conservatively,
even for bases zero and one. For other exponents a compile-time table gives
the largest fitting base. At 0 and 1 all bases fit; for each `2 ≤ e < 64`,
`1` fits and `(2^32)^e` does not. Monotonicity and the two adjacent checked
power assertions establish each binary search boundary. Tests independently
multiply in `u128`, checking conversion to `u64` at every step.

`guarded` performs only scalar comparisons and a bounded table read before
the callbacks. Kani `kernel::product::power::power_guard` checks arbitrary
operands and authentication outcome: neither callback runs outside those
bounds, and computation requires successful authentication and unchanged
operands. Tests trap both callbacks for `2^8388610` and other overflows.
There is no result or scratch heap reservation on this fixed-width path
before the guard. Ordinary kernel evaluation to obtain the two input
literals is separate. Only after successful authentication does the adapter
use `u64::checked_pow`, then render and intern the exact decimal, reserving
work for arithmetic and checking space in the work budget for the digits.
Rust checked arithmetic and decimal conversion are trusted. Equal canonical
literals compare by interning in the same checker without successor expansion.

## Reproduction

Use pinned Lean 4.38.0-rc1 (`4b0b4e96`) with `leanexport` on `PATH`,
Python 3, and a clean `trial332` source tree. Generated data stays in `target`.

```sh
cargo test --locked --lib kernel::product::power
bash scripts/check-proof.sh
bash scripts/check-nat-power.sh target/operator-inputs/trial332
```

The script checks the Lean fixture and exports `Nat.pow`, `BitVec.ofNatLT`
and `UInt32.size` from `Init`. The isolated comparison extracts the upper
bound from the type of the partially applied `BitVec.ofNatLT`. With native
power disabled, conversion exhausts the remaining 99,906 work units. With
power enabled it succeeds in 11,105, including authentication. Direct `2^32`
uses 10,406 units. Rechecked same-type mutations of power, multiplication,
addition and the step helper decline native reduction and follow their actual bodies.

The optional 11,260-record prefix is a separate diagnostic. With power alone
the earlier comparison still stops at record 11,086 (413 verified). Production
integration must use the single shared native dispatcher, suppress all arms
during authentication, and retain the lazy literal view for comparison.
The authenticated comparison arm was not staged for this run. Reproducing
the `Char.ofNatAux` stop at 11,108 with comparison alone and measuring the
next stop with both arms remain integration checks, not claimed coverage.
