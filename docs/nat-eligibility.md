# Native Nat eligibility (LEAN-45)

**No new production acceptance.** `src/nat_eligibility.rs` implements a
sufficient condition for three direct `Nat.rec` schemas. It does not implement
conversion, evaluate literals or compute an arithmetic result. The only
adapters are fixtures under `cfg(test)` and `cfg(kani)`. In particular,
`check_records` publishes signatures. The [direct recursion checker](recursive.md)
checks the Nat equations but publishes only a `Recursor::Direct` marker on the
recursor signature, not the rules. The checked operation bodies, family roles
and equations needed to construct a `CheckedDeclView` are not available.
Do not use `Inductive::check_structure` as proof of recursor semantics.

## Contract and assumptions

`authenticate(&CheckedDeclView, NameId)` returns an opaque `ValidatedNatOp<'_>`
or `CheckError::Unsupported`. The descriptor borrows the exact immutable view;
LEAN-42 must check `matches(view, head)` before dispatch and use the descriptor's
`op()`, `nat()` and `result()` for that application only. Equal numeric IDs in
two exports do not suffice. LEAN-17 owns checked operands in the same Nat
family; LEAN-38/42/48 own computation. A decline gives no native step, not a
proof of invalidity. Ordinary checked conversion is independent.

Before enabling a production adapter the following obligations remain:

- LEAN-12: supply one stable export-local view over **already checked** safe,
  closed, monomorphic definitions. Resolve exact hierarchical names to unique
  canonical IDs and operation roles, including helpers. Do not expose pending,
  unsafe, circular, opaque or unverified definitions. Bind types, bodies,
  dependencies and family evidence to that same immutable snapshot.
- LEAN-18 and the recursor owner LEAN-46: supply checked singleton Nat in
  `Type`, no parameters or indices, and its one-universe, one-motive, two-minor
  non-K recursor with the actual two checked equations (zero fields, one field).
  LEAN-21: supply the corresponding checked enumeration Bool with no fields.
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

| Role | Base | Successor |
| --- | --- | --- |
| Add on second operand | `a` | `succ acc` |
| Mul on second operand | `zero` | `add acc a`, rechecking the actual helper at its referenced ID |
| Beq on first operand | true only at zero | false at zero; compare predecessors otherwise |

Beq uses nested recursion and returns the actual ordered Bool IDs. Other
operators, including Lor, have **no** positive schema here. Neither a sampled
truth table nor an unfamiliar wrapper qualifies. In particular the ordinary
`Nat.brecOn` / `Nat.add._f` wrapper needs its own dependency proof. Extending
the enum alone changes no verdict.

## Evidence and limits

Run from the root with the toolchains in the README and fixture instructions:

```sh
cargo test --locked --lib nat_eligibility::
bash scripts/check-proof.sh
lean tests/fixtures/NatEligibility.lean
cargo build --release --locked
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
python3 scripts/check-nat-eligibility.py "$ARCHIVE" target/release/leanfish
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "${CARGO_TARGET_DIR:-target}/release/leanfish"
```

`BASE` is a separately preserved locked release binary. Lean 4.38.0-rc1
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

### Local cb9adefe replay, R-1016

The identical bytes went to `leanchecker --from-export /dev/stdin` and the
locked release binary. Constants now decode. A definition using undeclared
`Nat.add` fails lookup as `invalid: unknown constant`. For the fresh Lean
controls, the `Nat` group at line 51 now checks. The first unsupported
declaration is `Control.add` at line 77 (`constant in a type`). The script
checks each preceding declaration prefix, the prefixes immediately before and
through the stopping declaration and the entire stream. All four frozen inputs
stop **before eligibility**. The addition and Lor inputs now pass the `True`
singleton at line 122. In the multiplication and swapped-Bool inputs,
`False` and `True` are definitions, not inductive groups. Checking the `Bool`
group does not establish the constructor roles required for native comparison.

| `bad/bad-prelude` input | Pinned Lean default kernel | First unsupported declaration (line, reason) |
| --- | --- | --- |
| nat-add-native | accepts | `isZero` (143, constant in a type) |
| forged-nat-mul-false | accepts | `True.intro` (136, constant in a type) |
| nat-lor-sampled | accepts | `isZero` (143, constant in a type) |
| forged-bool-swapped-beq-false | rejects `bad_bool_eq` | `True.intro` (136, constant in a type) |

Local base `b24bf52a696dbd86dfe3b38478e1cf341b96f68b` versus this worktree:
493 unchanged outcomes (53 good accepted, 68 bad rejected, 372 unsupported),
no wrong or lost decisions, crashes or timeouts. The complete accepted streams
contain 38 definitions, two theorems and 22 inductive groups (22 types,
25 constructors and 22 recursors). Including partial streams, both runs of
`structures::frozen_progress` report 39,594 parsed records, 1,995 verified
declarations and 558 published groups. The dominant stops are `structure shape`
(144, including 17 `PProd`), `structure formation or field` (49, including
38 `Array`) and `constant in a type` (43). **Zero additional fully checked
declarations, zero additional complete verdicts, zero changed decline reasons.**
This is not an independent integrated result. Keep CI and review, and require
lean-ops paired public and full Mathlib reports on the exact refreshed base
and integrated head, with no wrong/lost decisions or errors. Full Mathlib is
not mounted here. Recheck after integration rather than extrapolating from
isolated schemas or this public sample.
