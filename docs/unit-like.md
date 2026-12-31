# Uniqueness for conversion

**No release gains.** `kernel::unit_like::is_unit_like` is built for tests and
Kani only. Its question is whether **any two checked inhabitants of the same
type** are definitionally equal, not whether the type has an inhabitant.
`Ok(false)` leaves ordinary conversion available. A consumer must first check
both terms and establish a common type by conversion. The isolated consumer
in `tests/fixtures/unit_types.rs` models locals in a checked context. It
compares both types in the later declaration's prefix, lifting the earlier
type's free indices past intervening locals but not indices bound by products
or previous fields. Only after an exact match does it query uniqueness in
that same prefix, with variable identity as a fallback. It is not an export
checker.

`CheckedTypes` must supply the following evidence, never raw export flags:

- `head` reduces a well-scoped type. `Proposition` means its inhabitants are
  proofs subject to established proof irrelevance, not that the type is `Prop`.
- For data, check the declaration, arity, constructor count and structure eta
  eligibility independently. Indexed data declines. Exactly one constructor
  with eta admits the field rule. Zero **fields** succeeds vacuously; zero
  **constructors** does not. `field` supplies each instantiated field type in
  a child context with the parameters substituted and earlier fields bound.
  Every field must qualify. A missing field still declines after a non-unit one.
- For a product, `codomain` supplies a child context extended by an arbitrary
  fresh argument and the result type in that context. Only the result has to
  qualify. Neither constructor nor function eta expansion is performed here.

Provider errors propagate. Missing evidence and exhaustion of the 128-node
per-query budget (including cycles) are unsupported, not mismatches.
Activation requires checked constants, installed declarations and scoped
instantiation (LEAN-12/15/19), and typed conversion with LEAN-30. On base
`e795b0b76a86e5c01349cb16c65ff8b1dc1d6fcd`, `Decoder::next_record` declines
`const` and inductive semantics; `BinderType` represents only sorts and
variables. The theorem and definition signature checks cannot authorize
`P x ≡ P y`. The manager confirmed this boundary on LEAN-31 (P-1156).

## unit_like_baseline

Use the [pinned toolchain](../tests/fixtures/README.md) with `lean`,
`leanexport` and `leanchecker` on PATH (Lean 4.38.0-rc1, `4b0b4e96`).
Save the baseline binary before changing the checker; keep outputs in `target`.

```sh
mkdir -p target
cargo build --release --locked
cp "${CARGO_TARGET_DIR:-target}/release/leanfish" target/unit-base
export LEAN_PATH=target
lean -R tests/fixtures -o target/UnitLike.olean tests/fixtures/UnitLike.lean > target/kernel.txt
lean tests/fixtures/BadUnitLike.lean  # expected exit 1: four P x vs P y mismatches
for name in emptyFields flagControl dependent nested resultControl indexControl noEtaControl; do
  leanexport UnitLike -- "$name" > "target/$name.ndjson"
done
sed 's/"arg":29,"fn":10/"arg":7,"fn":10/' target/flagControl.ndjson > target/badFlag.ndjson
for name in emptyFields flagControl badFlag; do
  leanchecker --from-export "target/$name.ndjson"; echo "Lean $?"
  target/unit-base < "target/$name.ndjson"; echo "base $?"
done
```

The first independent pair, before Rust changes: `emptyFields` uses `h : P x`
as `P y` for arbitrary `x y : U`; Lean accepts (0). Lean rejects `badFlag`
(1, declaration type mismatch). Its **synthetic** stream changes the valid
`flagControl` conclusion from `P x` to `P y` (argument `bvar 2` → `bvar 1`
under `h`, not a change to `h`'s type). Lean accepts the control (0).
Base and candidate return **2, `unsupported: expression`** for all three,
first `const` at line 6 for `U`, line 7 for both `Flag` streams.

```sh
cargo build --release --locked
export LEANFISH_UNIT_LIKE_DIR=target
bash scripts/check-release.sh target/release/leanfish
cargo test --locked --lib unit_like
bash scripts/check-proof.sh
```

`UnitLike.lean` runs `Kernel.isDefEq` on distinct fresh locals. For the nested
and dependent positives it submits theorem terms directly with `addDecl`:
elaboration of bare `h` can fail even when the kernel accepts the term.
`unit_like_differential` exercises the same Rust predicate on model inputs.
The directory variable additionally checks live `kernel.txt` against the
recorded results and runs `unit_like_release_boundary` on complete exports,
renamings and four synthetic conclusion mutations. Without it CI exercises
the isolated comparisons and renamed constant prefixes. No Lean result is
passed to the checker.

| Type of distinct locals | Lean kernel | Isolated comparison |
|---|---|---|
| `U` | true | true |
| `Flag` with a Bool field | false | false |
| `(bit : Bool) → Tag bit` | true | true |
| `Certified` with `Cell U` and a dependent proof | true | true |
| `U → Bool` | false | false |
| `Indexed true` | false | unsupported |
| `NoEta` with a U field | false | false |

Lean's export replay accepted all seven genuine exports, including the
reflexive controls, and rejected all four mutated controls. Both release
binaries declined all eleven at `const`. Those declines are not evidence for
either side of the comparison.

## Bounded proofs

`src/kernel/unit_like/proofs.rs` runs the actual decision with symbolic
providers, Kani 0.69.0, unwind 3 and unwinding checks enabled. Both harnesses
use leaves drawn from an empty eligible record, proof, two-valued type or
missing evidence. `unit_like_structure_rule` ranges over both eligibility
and index flags, 0–255 constructors and 0–2 fields. Its independent oracle
checks membership of a missing or distinguishable field in the active slots,
not the traversal loop. Five covers include zero fields, proof plus empty
record, later mismatch and both causes of decline. `unit_like_product_rule`
checks one binder and a result family selecting either the outer or fresh
local's evidence, asserting that the body is queried only in the child.
Four covers include both directions of domain/result disagreement and
missing binder or result. These do not prove provider correctness, arbitrary
recursion, Lean's eta or proof irrelevance rules, or end-to-end soundness.

## unit_like_frozen_replay

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
head_bin="${CARGO_TARGET_DIR:-target}/release/leanfish"
python3 scripts/check-arena.py "$archive" target/unit-base "$head_bin"
tar tf "$archive" | grep -E '/(tutorial/1(0[789]|10)|renovation/1(2[89]|3[0-5]))_' |
while read -r name; do
  tar xOf "$archive" "$name" > target/case.ndjson
  echo "$name"; grep -nm1 '"const"' target/case.ndjson
  leanchecker --from-export target/case.ndjson; echo "Lean $?"
  for bin in target/unit-base "$head_bin"; do
    "$bin" < target/case.ndjson; echo "$bin $?"
  done
done
```

Exit codes; every 2 has first diagnostic `unsupported: expression` at the
listed `const` line. Lean rejects the four negative theorems, not the
declaration alone in 134.

| Frozen case | Lean | Base | Candidate | First const |
|---|---:|---:|---:|---:|
| tutorial/107_unitEta1 | 0 | 2 | 2 | 7 |
| tutorial/108_unitEta2 | 0 | 2 | 2 | 7 |
| tutorial/109_unitEta3 | 0 | 2 | 2 | 7 |
| tutorial/110_indexedUnitEta | 1 | 2 | 2 | 7 |
| renovation/128_unitLikePi | 0 | 2 | 2 | 7 |
| renovation/129_unitLikeStruct | 0 | 2 | 2 | 7 |
| renovation/130_unitLikeProofField | 0 | 2 | 2 | 5 |
| renovation/131_unitLikeNested | 0 | 2 | 2 | 7 |
| renovation/132_notUnitLikeStruct | 1 | 2 | 2 | 7 |
| renovation/133_notUnitLikePi | 1 | 2 | 2 | 7 |
| renovation/134_UnitFieldNoEta | 0 | 2 | 2 | 7 |
| renovation/135_notUnitLikeNoEta | 1 | 2 | 2 | 7 |

Local author replay against the R-283 working tree: all 493 outcomes
unchanged (28 accepted, 15 invalid, 4 malformed, 446 unsupported), zero
wrong or lost decisions or execution errors. This is **not** independent
revision-pinned validation. Neither P-1518 nor P-1739 covers the corrected
draft. Per P-1815, the independent report on C-32 must pin the published
head and `git merge-base origin/main HEAD` by full SHA and be repeated after
any refresh. Record new correct decisions separately from lost correct
decisions, wrong decisions and execution errors (each must be zero for the
last three), plus first declines on the 493 cases and full Mathlib separately.
Keep CI, proof checks and review tied to that measured revision.
