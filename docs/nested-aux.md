# Nested auxiliary families: isolated transformation

`examples/nested_aux/specialize.rs` is exercised by `tests/nested_aux.rs`,
not by the release checker. It transforms **assumed checked** inputs. A
successful transformation is neither a type check nor permission to publish
any constant. There is no second environment, export reader or classifier.

## Input and inverse

One call to `specialize` takes occurrences from one borrowed `Origin`
(the current group's member, ordered parameter domains, universe arguments).
The intended adapter needs:

- LEAN-41 approval, including the canonical container member, actual site
  with residual indices, number of intervening binders, and **ordered**
  uniform arguments expressed in the origin parameter context. An argument
  depending on a site-local variable cannot be abstracted this way.
- A shared LEAN-37 checked block for each container instantiation, with
  universe substitution already applied, a known parameter count, and
  family and constructor types **after** stripping the common parameters.
  Constructor owners are canonical family IDs, not recursor positions.
  Typing, uniformity of the original container, positivity, universe
  eligibility and complete coverage of nested occurrences are prerequisites.

The views are constructed only in tests on this base. Their names and
levels are canonical IDs, not strings. Terms support sorts, bound variables,
constant-headed spines, products and lambdas; no conversion, variable-headed
application, beta reduction or equality of noncanonical levels is inferred.

Reserve the whole block before rewriting any telescope. A private allocation
identifies each plan; slots in that allocation identify its families and
constructors. A repeated approved spine shares its entries, but two different
spines of the same block do not. `Original` cannot denote an `Auxiliary`,
even for a name such as `_nested.Cov_1.mk`. A slot from another plan cannot
be restored here.

For a residual type under `d` binders, indices below `d` remain local;
index `d + j` selects uniform argument `n - 1 - j` out of `n`, lifted by
`d` with a cutoff for binders inside the argument. Products and lambdas
visit the domain at the current depth and only increment for the body.
After substitution, replace exact original heads, levels and lifted prefixes
with the reserved head, origin levels and origin variables in declaration
order. Traverse the remaining indices or fields, check constructor results
against their mapped owners and wrap the type in the origin domains.
Restoration exchanges the prefixes in the opposite direction. It requires
exact auxiliary identity, levels, scoped variables and residual arity.
Unrelated original heads are preserved, never interpreted as auxiliaries.

An ordinary field can still share a **reserved** head. For example, an
`Envelope (Rose α)` constructor with a `Parcel Unit` field specializes on
its own, preserving that field. If the same plan also reserves `Parcel
(Rose α)`, the field's prefix does not match and the whole plan declines.
`ordinary_field_sharing_a_reserved_head_declines` checks both cases. Until
the adapter distinguishes ordinary uses from mandatory approved sites, a
prefix mismatch cannot safely be treated as an ordinary use.

Missing inputs, unsupported shapes, mismatches and exhausted bounds return
`Unsupported`. Limits: 64 views, declarations per block and total entries;
48 parameters, declaration levels, traversal depth and local depth per walk;
4,096 budget units per plan or public rewrite (visited nodes plus charges
for levels and generated prefixes). This bounds the transformation, not
construction or destruction of an arbitrary input tree.

## Differential controls

Use the Lean 4.38.0-rc1 toolchain (`4b0b4e960f459d46bcc702df65fcda065cba602f`)
from `tests/fixtures/README.md`, with its `bin` on `PATH`. From the root:

```sh
mkdir -p target
export LEAN_PATH=target
lean -R tests/fixtures -o target/NestedAux.olean tests/fixtures/NestedAux.lean
leanexport NestedAux -- Rose Chain > target/nested-aux.ndjson
leanchecker --from-export target/nested-aux.ndjson
status=0
lean -R tests/fixtures tests/fixtures/BadNestedAux.lean > target/bad-nested.log 2>&1 || status=$?
test "$status" = 1 || exit 1
grep -F "reserved prefix '_nested'" target/bad-nested.log || exit 1
grep -F "declaration type mismatch, 'captured'" target/bad-nested.log || exit 1
cargo test --locked --test nested_aux
cargo test --locked --test cli inductives
cargo build --release --locked
bin=${CARGO_TARGET_DIR:-target}/release/leanfish
"$bin" < target/nested-aux.ndjson  # expected exit 2: unsupported expression
```

Lean accepted the positive source and replay. `Rose.rec_1` has major premise
`Parcel (Rose α)` and a `pack` minor taking `value : Rose α` and its IH.
The independently specified Rust family is `Π α : Type, Type` and its
constructor is `Π α : Type, Rose α → Aux α`. `Chain.rec_1` has major premise
`Probe α (fun i => Chain α i)`. Under the `step` index, the lambda's domain
is `#1` and its body is `Chain #2 #0`; without the index these become `#0`
and `Chain #1 #0`. Tests check both representations, not just a round trip.
The release checker stopped at the first `const` (line 10).

Lean rejected the literal `_nested` declaration as reserved, and separately
rejected `captured` at kernel `addDecl`: `Lookalike.Parcel_1 (Rose Unit)`
is not `Parcel (Rose Unit)`. These are negative source controls, not a
negative export. Rust uses synthetic original IDs, foreign auxiliary IDs,
changed levels, prefixes and binder indices. The repeated Pi argument and
second mutual member are synthetic transformation cases, not claims of
classifier or recursor support.

## Proof scope

`bash scripts/check-proof.sh` runs Kani 0.69.0 on the actual helpers in
`examples/nested_aux/term.rs`. The four local harnesses passed all eight
cover goals, with unwinding assertions enabled.

- `auxiliary_freshness`: arbitrary slots and original `u32` name, two live
  scopes; distinct tags and scopes, equality within a scope iff slots agree.
- `auxiliary_binder_shift`: arbitrary `usize` index, cutoffs, parameter
  counts and shifts through 48. `lift` preserves local indices and outer
  parameter slots, and `parameter` selects the reversed declaration slot.
- `auxiliary_uniform_arguments`: `exchange` iff head, one level, two ordered
  argument tokens and residual arity match a three-token input; includes
  a swapped-prefix counterexample. Unwind 10.
- `auxiliary_inverse`: exchange a two-token prefix for one and back with
  one residual token, symbolic levels and head; check exact recovery and
  rejection of a different slot. Unwind 10.

The last two use symbolic `u8` tokens, not a proof of recursive term
equality. These checks do not prove the traversal, adapter, block reservation
loop, complete telescope construction, substitution theorem, recursor
semantics or end-to-end soundness.

## Frozen replay and integration

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
for file in good/other/nested-{binder-index,pi-arg-nested,via-second-mutual}.ndjson \
            bad/bugs/nested-name-capture.ndjson; do
  tar -xOzf "$archive" "$file" > target/replay.ndjson || exit 1
  echo "$file"
  leanchecker --from-export target/replay.ndjson || echo "Lean exit $?"
  "$bin" < target/replay.ndjson || echo "leanfish exit $?"
done
```

| Unmodified case | Lean default kernel | Locked release stdin, first `const` |
| --- | --- | --- |
| `good/other/nested-binder-index` | accept 0 | unsupported: expression 2, line 7 |
| `good/other/nested-pi-arg-nested` | accept 0 | unsupported: expression 2, line 19 |
| `good/other/nested-via-second-mutual` | accept 0 | unsupported: expression 2, line 14 |
| `bad/bugs/nested-name-capture` | reject 1, `boom` type mismatch | unsupported: expression 2, line 115 |

`Decoder::next_record` stops before these groups; even past that boundary,
`Inductive::check_structure` checks references but declines nested recursors.
Neither result exercised specialization.

Per LEAN-44 board P-1161/P-1348, the checked adapters above, independent
nested recursor construction and validation, and integration with the single
checked environment remain outstanding.

## Paired verification

P-1954 compared divergent tips: `50868cc6` lacked the product-domain
checker in `2181d3ce` and declined both cases below with `product as a
binder domain`. Factory merge `ed1029e5` includes both parents and retains
the product, eta and auxiliary proof gates. Local locked release replay:

| Frozen input | Lean default kernel | `2181d3ce` and `ed1029e5` (each) |
| --- | --- | --- |
| `bad/bugs/open-term-cache-context.ndjson` | reject 1, application type mismatch | invalid 1, product type mismatch |
| `good/tutorial/029_defEqLambda.ndjson` | accept 0 | accept 0 |

All 493 public outcomes matched the integrated base: 29 accepted, 16 invalid,
4 malformed and 444 declined (439 expressions, two format versions, one
axiom, one universe parameter limit and one product requiring conversion).
No wrong or lost decisions, crashes, timeouts or execution errors. **Zero
new fully checked declarations and zero whole-file gains**: production
sources are unchanged from the base. The two decisions belong to LEAN-22.

For independent replay, pin the full base and **published** C-34 head SHAs
from Factory, not the local merge. Use fresh remote-tracking refs and locked
release binaries built from those exact revisions. Check both controls on
each arm: a pair of declines would not count as a loss in `check-arena.py`.

```sh
test "$(git rev-parse origin/main)" = "$BASE_SHA" || exit 1
test "$(git rev-parse origin/factory/lean-44)" = "$HEAD_SHA" || exit 1
git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA" || exit 1
mkdir -p target || exit 1
tar -xOzf "$archive" bad/bugs/open-term-cache-context.ndjson > target/cache.ndjson || exit 1
tar -xOzf "$archive" good/tutorial/029_defEqLambda.ndjson > target/lambda.ndjson || exit 1
for bin in "$BASE_BIN" "$HEAD_BIN"; do
  status=0
  "$bin" < target/cache.ndjson 2> target/cache.err || status=$?
  test "$status" = 1 || exit 1
  grep -q '^invalid:' target/cache.err || exit 1
  "$bin" < target/lambda.ndjson || exit 1
done
python3 scripts/check-arena.py "$archive" "$BASE_BIN" "$HEAD_BIN"
```

Per P-2097, record both full SHAs, per-input changes, first declines and
errors on the LEAN-44 board. Local checks do not cover full Mathlib. Keep
AC-15/17 open until the independent 493-case and full Mathlib pair has no
lost or wrong decisions, crashes, timeouts or execution errors, and CI, all
proofs and independent review pass on that same published head.
