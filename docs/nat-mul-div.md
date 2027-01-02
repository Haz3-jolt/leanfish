# Closed natural multiplication, division, remainder and gcd

## Integration status

The release checker [checks natural literals](naturals.md), but that doesn't
tell it what a function named `Nat.mul` computes. The [kernel](../src/kernel.rs)
compiles this [reducer](../src/kernel/nat_mul_div.rs) only for tests and Kani.
It cannot change a release verdict.

The isolated `dispatch` checks for evidence matching the current export and
head before passing exactly two closed operands to `reduce`. Missing or
mismatched evidence yields `Unsupported`. An open operand, wrong arity or
operation outside this slice gives `Ok(None)`, never inequality. `Ok(Some(n))`
is a computed number, not acceptance of a declaration. The synthetic witness
and identities in the [fixtures](../src/kernel/nat_mul_div/fixtures.rs)
**assume** authentication. The
tests model a same-name replacement by a different export, not by checking
the replacement's body. No name, finite set of evaluations or Lean verdict
establishes eligibility. For example, constant-zero `Nat.mul` has the right
type but disagrees with multiplication at `(1,1)`.

Before release conversion can use this reducer, it needs two things:

1. A `ValidatedNatOp` for an authenticated definition. The binary dispatcher
   must check `matches(view, head)`, Nat argument
   and result identities and saturation. An unrecognized body must remain
   unsupported. In particular, direct recursor multiplication controls do not
   supply witnesses for division, remainder or gcd.
2. An adapter for the [checked representation](../src/natural.rs) of zero,
   small values and interned large literals.
   Recover the canonical digits (never interpret an intern index as the
   value), adapt them to `Natural<DIGITS>` and route the four cases to
   `reduce(&ValidatedNatOp, &Natural<DIGITS>, &Natural<DIGITS>)`. Return the
   result under the same checked Nat identity. No second environment or
   production fixture constructor is needed.

## Representation and rules

`Natural` stores a fixed number of little-endian base-ten digits with implicit
high zeros. The ASCII adapter admits `0` or a nonzero digit followed by digits.
The ordinary fixtures use 256 places. A longer input or unrepresentable product
declines, including overflow of the final carry. There is no truncating cast,
unary expansion, recursion or allocation proportional to a numeral's value.

- Multiplication adds one shifted row at a time. Each cell including carry
  is at most `9 + 9*9 + 9 = 99`, so `u8` suffices. Two nonzero operands of
  lengths `m,n` require at least `m+n-1` positions.
- `div_rem(a,0) = (0,a)`. For `b > 0`, each prefix has remainder `r < b`.
  Bringing down digit `d` gives `10*r+d < 10*b`, so at most nine subtractions
  produce one quotient digit. The temporary fits one extra place beyond the
  divisor, and never exceeds the consumed dividend prefix, even for a full-width
  divisor. Subtraction follows comparison, with the biased digit difference in
  `0..=19`. The resulting `a = b*q+r` and `r < b` determine the pair uniquely.
- Euclid replaces `(a,b)` with `(b,a mod b)` while `b` is positive. This
  preserves common divisors and strictly decreases the second argument.
  The final first argument includes the case `gcd(0,0) = 0`.

## Bounded evidence

Run `bash scripts/check-proof.sh` with the [pinned proof tools](soundness.md#machine-checked-obligations).
The [harnesses](../src/kernel/nat_mul_div/proof.rs) call the same const-generic Rust code, not
a separate arithmetic model. Bounds and expected reachable covers:

- `eligibility` (unwind 3, seven covers) compares arbitrary `u32` export and
  name IDs with one witness. It varies whether evidence is present, Mul versus
  Add, one versus two arguments and whether the second argument is closed.
  All supplied values are zero.
- `multiplication` (unwind 3, three covers) multiplies two digits from 0 to 9.
  Two places must hold the exact product. One place must either hold the
  product or give a size decline if it doesn't fit.
- `division` (unwind 4, four covers) checks one-place operands from 0 to 9
  with divisor zero or quotient below four. It checks both results against
  the zero equations or the Euclidean specification.
- `gcd` (unwind 4, three covers) checks one-place operands from 0 to 3.
  It checks the zero pair separately, then divisibility and maximality among
  all possible positive common divisors for the other pairs.

These are not proofs of arbitrary-length arithmetic, multi-place shifts or
borrow chains, witness issuance, typing, conversion or optimized code. Wider
cases, including `2^64 * 2^64`, are tests. Kani, its translation and solver,
Rust and the toolchain remain trusted as in the main soundness notes.

## Replay

Run the isolated Rust tests from the repository root:

```sh
cargo test --locked --lib kernel::nat_mul_div
cargo test --locked --release --lib kernel::nat_mul_div
```

For the [differential check](../scripts/check-nat-mul-div.py), put Lean
`4.38.0-rc1` (`4b0b4e960f459d46bcc702df65fcda065cba602f`) on `PATH`.
Set `ARCHIVE` to the [frozen Arena download](performance.md#local-arena-replay)
or omit `--frozen "$ARCHIVE"` to skip the four archive cases.

```sh
cargo build --locked --release
python3 scripts/check-nat-mul-div.py --frozen "$ARCHIVE" target/release/leanfish
```

The script checks 15 `rfl` examples and 15 wrong right-hand sides in both
Lean and the isolated Rust tests. It requires an actual type mismatch per
negative example. The release CLI fixture stops at `unchecked natural type`
on the first literal, before checking the application. Only the isolated
dispatch tests exercise the operation evidence gate.
With the archive it also passes the original bytes on stdin to both tools
and tests release prefixes through the inductives, literals and first failing declaration.
Before the first declaration the prefix must exit 1 with `malformed: no checked declaration`.
Prefixes before and after the first literal and immediately before the failing
declaration must pass. Including that declaration must give the same exit
and diagnostic as the full export.

On `cb9adefe`, Lean rejects `div_seven_zero` (`Nat.div 7 0 = 7`, line 5523
of `bad/bugs/nat-div-zero.ndjson`). At `c11694fd3a76`, Leanfish checked
`False` at line 17, `Not` at 27, zero at 1340 and the definition at 1345,
but declined at `Nat.le_of_ble_eq_true.match_1_1` on line 1534. At `6c5e312d`,
[positive literal reduction](naturals.md) gets past that definition. Leanfish
rejects `div_seven_zero` at 5523 with `invalid: product type mismatch`,
without invoking the isolated division implementation.

Lean's default kernel **accepts** the three
`bad/bad-prelude/forged-nat-{mul,mod,gcd}-false.ndjson` exports. In each, the
release checker checks inductives `Eq`, `Bool` and `Nat` at lines 58, 84 and 122
and definitions `False`, `True` and `True.intro` at lines 126, 131 and 136.
It checks zero at 139, the constant-zero operation and `lem`, then rejects
`bad_eq` at 164 (165 for remainder) with exit 1, `invalid: product type mismatch`.
These are existing base decisions by ordinary conversion, not native reductions
or evidence of operation authentication.

In a historical [paired replay](soundness.md#evidence-from-arena-streams),
release builds of `980cb04a4576` and `0a279b51deb5` agreed on all 493
downloadable `cb9adefe` cases: 172 of 258 valid inputs accepted, 157 of 235
invalid inputs rejected, 164 declines and no wrong decisions or errors.
Both declined full Mathlib separately. Nine other large valid cases weren't
measured. This was a local comparison, not an official score.
