# Closed natural multiplication, division, remainder and gcd

## Integration status

`src/kernel/nat_mul_div.rs` is compiled only for tests and Kani. **No new
release verdicts from this module.** At `980cb04a4576`, the checker resolves
constants and [checks natural literals](naturals.md), but no conversion call
site supplies eligible operations and closed natural operands to this reducer.

The isolated `dispatch` checks for evidence matching the current export and
head before passing exactly two closed operands to `reduce`. Missing or
mismatched evidence yields `Unsupported`. An open operand, wrong arity or
operation outside this slice gives `Ok(None)`, never inequality. `Ok(Some(n))`
is a computed number, not acceptance of a declaration. The synthetic witness
and identities in `nat_mul_div/fixtures.rs` **assume** authentication. The
tests model a same-name replacement by a different export, not by checking
the replacement's body. No name, finite set of evaluations or Lean verdict
establishes eligibility. For example, constant-zero `Nat.mul` has the right
type but disagrees with multiplication at `(1,1)`.

For integration, replace the fixtures and isolated dispatch, not the release
decline, with these prerequisites:

1. LEAN-45 must supply `ValidatedNatOp` for an authenticated definition. The
   proposed LEAN-42 binary dispatcher must check `matches(view, head)`, Nat argument
   and result identities and saturation. An unrecognized body must remain
   unsupported. In particular, direct recursor multiplication controls do not
   supply witnesses for division, remainder or gcd.
2. LEAN-69 (`61faa1a53880`), not LEAN-17, supplies checked zero, small values
   and interned large literals.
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

Run `bash scripts/check-proof.sh` with the [pinned proof tools](soundness.md).
`src/kernel/nat_mul_div/proof.rs` calls the same const-generic Rust code, not
a separate arithmetic model. Bounds and expected reachable covers:

| Harness | Domain and assertions | Unwind | Covers |
| --- | --- | ---: | ---: |
| `eligibility` | Arbitrary `u32` export and name against one witness, optional evidence, Mul vs Add, one or two arguments, open vs closed last argument, zero operands | 3 | 7 |
| `multiplication` | Both digits 0–9; exact product at capacity two, exact result or size decline at capacity one | 3 | 3 |
| `division` | Both digits 0–9 at capacity one, divisor zero or quotient below four; both projections, zero equations and Euclidean specification | 4 | 4 |
| `gcd` | Both digits 0–3 at capacity one; zero pair, divisibility and maximality among all possible positive common divisors | 4 | 3 |

These are not proofs of arbitrary-length arithmetic, multi-place shifts or
borrow chains, witness issuance, typing, conversion or optimized code. Wider
cases, including `2^64 * 2^64`, are tests. Kani, its translation and solver,
Rust and the toolchain remain trusted as in the main soundness notes.

## Replay

Use Lean `4.38.0-rc1` (`4b0b4e960f459d46bcc702df65fcda065cba602f`) on `PATH`:

```sh
cargo test --locked --lib kernel::nat_mul_div
cargo test --locked --release --lib kernel::nat_mul_div
cargo build --locked --release
python3 scripts/check-nat-mul-div.py --frozen /opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz target/release/leanfish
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

On cb9adefe, Lean rejects `div_seven_zero` (`Nat.div 7 0 = 7`, line 5523 of
`bad/bugs/nat-div-zero.ndjson`). The release checker checks `False` at line 17
and `Not` at line 27. It accepts zero at 1340 and the definition at 1345,
then checks `Nat.le_of_ble_eq_true.match_1_1` on line 1534 via checked iota.
It rejects `div_seven_zero` at 5523 with `invalid: product type mismatch`,
without invoking the isolated division implementation.

Lean's default kernel **accepts** the three
`bad/bad-prelude/forged-nat-{mul,mod,gcd}-false.ndjson` exports. In each, the
release checker checks inductives `Eq`, `Bool` and `Nat` at lines 58, 84 and 122
and definitions `False`, `True` and `True.intro` at lines 126, 131 and 136.
It checks zero at 139, the constant-zero operation and `lem`, then rejects
`bad_eq` at 164 (165 for remainder) with exit 1, `invalid: product type mismatch`.
These are existing base decisions by ordinary conversion, not native reductions
or evidence of operation authentication.

Independent replay P-9696 (`980cb04a4576` vs pre-merge `0a279b51deb5`) matched all 493
measured Arena outcomes: 172 valid acceptances, 157 invalid rejections and 164
declines. Both revisions declined full Mathlib. There were no gains, losses,
wrong decisions or errors. Nine large valid cases were not measured. Repeat
the paired check on the integrated revision and its base.
