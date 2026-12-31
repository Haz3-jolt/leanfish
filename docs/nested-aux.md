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
lean -R tests/fixtures tests/fixtures/BadNestedAux.lean  # expected exit 1
cargo test --locked --test nested_aux
cargo test --locked --test cli inductives
cargo build --release --locked
bin=${CARGO_TARGET_DIR:-target}/release/leanfish
"$bin" < target/nested-aux.ndjson  # expected exit 2 on 8dbedd9c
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

For paired measurements, record the published base and head commits and
use locked release binaries built from those exact revisions. Reject a
divergent pair before replay:

```sh
git merge-base --is-ancestor "$BASE_SHA" "$HEAD_SHA" || exit 1
python3 scripts/check-arena.py "$archive" "$BASE_BIN" "$HEAD_BIN"
```

| Unmodified case | Lean default kernel | Locked release stdin, first `const` |
| --- | --- | --- |
| `good/other/nested-binder-index` | accept 0 | unsupported: expression 2, line 7 |
| `good/other/nested-pi-arg-nested` | accept 0 | unsupported: expression 2, line 19 |
| `good/other/nested-via-second-mutual` | accept 0 | unsupported: expression 2, line 14 |
| `bad/bugs/nested-name-capture` | reject 1, `boom` type mismatch | unsupported: expression 2, line 115 |

Factory merge `8f3f3212` includes base `8dbedd9c` and retains both the eta
and auxiliary proof harnesses. Local replay of `8dbedd9c` versus the
refreshed worktree left all 493 public outcomes unchanged
(28 good accepted, 15 bad invalid, 4 bad malformed, 446 declined). No wrong
or lost decisions, timeouts or execution errors observed. First declines:
436 expressions, six binder domains, two format versions, one axiom and
one universe parameter limit. **Zero new fully checked
declarations and zero whole-file gains.** No production code changed.
`Decoder::next_record` stops before these groups; even past that boundary,
`Inductive::check_structure` checks references but declines nested recursors.
Neither result exercised specialization.

Per LEAN-44 board P-1161/P-1348, the checked adapters above, independent
nested recursor construction and validation, and integration with the single
checked environment remain outstanding. P-1509 compared divergent tips
(`ed0932c5` and `5691db73`), not this integration. Per P-1690, Factory must
obtain independent paired cb9adefe and full Mathlib results on the published
integrated head, including per-input gains, losses, wrong decisions, first
declines, timeouts and errors. Neither the historical pair nor local replay
replaces those results, CI and independent review on the same head.
