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
check_decline() {
  status=0
  "$bin" < "$1" 2> target/decline.log || status=$?
  test "$status" = 2 && grep -Fx "unsupported: $2" target/decline.log
}
check_decline target/nested-aux.ndjson 'nested inductive recursors' || exit 1
```

Lean accepted the positive source and replay. `Rose.rec_1` has major premise
`Parcel (Rose α)` and a `pack` minor taking `value : Rose α` and its IH.
The independently specified Rust family is `Π α : Type, Type` and its
constructor is `Π α : Type, Rose α → Aux α`. `Chain.rec_1` has major premise
`Probe α (fun i => Chain α i)`. Under the `step` index, the lambda's domain
is `#1` and its body is `Chain #2 #0`; without the index these become `#0`
and `Chain #1 #0`. Tests check both representations, not just a round trip.
The release checker reaches the nested inductive recursor boundary on this
export. It does not run the isolated transformation.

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

Using `bin` and `check_decline` from the isolated replay, run this in Bash
to check the first diagnostic as well as the exit status. With `2652890f749a`
integrated, all four inputs reach the nested recursor boundary. The earlier
stops at `OfNat`, `OddList`/`EvenList` and `B.casesOn` on `eef75463ee49`
are historical, not current replay expectations.

```sh
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
for file in good/other/nested-{binder-index,pi-arg-nested,via-second-mutual}.ndjson \
            bad/bugs/nested-name-capture.ndjson; do
  tar -xOzf "$archive" "$file" > target/replay.ndjson || exit 1
  echo "$file"
  status=0
  leanchecker --from-export target/replay.ndjson || status=$?
  case "$file" in
    good/*) test "$status" = 0 || exit 1 ;;
    bad/*) test "$status" = 1 || exit 1 ;;
  esac
  check_decline target/replay.ndjson 'nested inductive recursors' || exit 1
done
```

| Unmodified case | Lean default kernel | First unsupported inductive (record) |
| --- | --- | --- |
| `good/other/nested-binder-index` | accept 0 | `Reach` (260) |
| `good/other/nested-pi-arg-nested` | accept 0 | `T` (355) |
| `good/other/nested-via-second-mutual` | accept 0 | `EvenTree` (278) |
| `bad/bugs/nested-name-capture` | reject 1, `boom` type mismatch | `Shadow` (394) |

The locked release returns exit 2, `unsupported: nested inductive recursors`,
on stdin in each case. `structures::frozen_progress` identifies the records.
None exercises specialization or yields a whole-file decision.

Per LEAN-44 board P-1161/P-1348, the checked adapters above, independent
nested recursor construction and validation, and integration with the single
checked environment remain outstanding.

## Paired verification

For C-34 at `d3372ab0ffbe7c755ab569e8701ae9bfe378eed3`, Factory event
15095 recorded passing checks after E-917 reported pending CI (event 15032).
The workflow ran formatting, strict Clippy, locked tests, the release build,
structure and release checks, and `bash scripts/test-kani-setup.sh` for the
full proof suite. E-995 records the arbiter's resolution. P-4825 measured
77 correct decisions, 416 declines and no changes against `dfda29fef86c`;
full Mathlib still declined. These results do **not** cover a refreshed head.

P-1954 compared divergent tips: `50868cc6` lacked the product-domain
checker in `2181d3ce` and declined both product controls. P-2315 repeated
the problem after LEAN-29: `0507c840` shared only `2181d3ce` with the new
base and declined `level-max-imax` with `too many universe parameters`.
P-2656 confirmed parity on `74fd6f0b` → `ec31a958`. P-2782 compared the
same head against `de714fd3`, **not** its ancestor: `ec31a958` lacked
export 3.1 support and its two proof harnesses.

Local R-517 replay (not the independent published pair): both parents of
the Factory merge passed `git merge-base --is-ancestor`:

- Base: `de714fd3c34bfc644faa40b6a7260a2e9f0c1d8d`
- Previous draft: `ec31a9588822db22df1e3dc265995400a2db7f90`
- Local merge: `166c37058aab4e14ebae251a67d281d1728c83ab`

`check-nested-aux-pair.sh` built both locked releases from the pinned
base and merge and checked the following controls on stdin:

| Frozen input | Lean default kernel | `de714fd3` and `166c3705` (each) |
| --- | --- | --- |
| `bad/bugs/open-term-cache-context.ndjson` | reject 1, application type mismatch | invalid 1, product type mismatch |
| `good/tutorial/029_defEqLambda.ndjson` | accept 0 | accept 0 |
| `good/perf/level-max-imax.ndjson` | accept 0 | accept 0 |

All 493 public outcomes and first decline reasons matched: 30 accepted,
16 invalid, 4 malformed and 443 declined (441 expressions, one axiom and
one product requiring conversion). Both format 3.1 inputs,
`bad/bugs/closure-level-subst.ndjson` and `bad/bugs/pi-closure-context.ndjson`,
now reach the expression boundary on both arms. This explains the two
diagnostic differences in P-2782 without changing a decision. No wrong or
lost decisions, crashes, timeouts or execution errors. **Zero new fully
checked declarations and zero whole-file gains**: production sources are
unchanged from the base. All 24 local Kani harnesses passed, including
the two export 3.1 checks and four auxiliary checks.

### Current integration gate

P-12741 reported parity on 493 cases and unsupported full Mathlib, but
`9a02e7c80efc` did not include `08fc4b084f4b` (LEAN-82). Test that pair
and the earlier divergent pairs with full history.
Require the ancestry diagnostic, not just a failure due to missing history
or stale refs.

```sh
reject_divergent() {
  local base=$1 stale=$2 common=$3 status=0 result
  test "$(git merge-base "$base" "$stale")" = "$common" || return 1
  result=$(bash scripts/check-nested-aux-pair.sh "$base" "$stale" "$archive" 2>&1) || status=$?
  test "$status" = 1 &&
    test "$result" = "Not an integrated pair: $base is not an ancestor of $stale"
}
reject_divergent 151964dcc495b8b7c1de60d3dea2aaa855836454 \
  1c61ec2b0f2952242fb97871dc9eef57d7270f89 a34c43517832eb822e54b44c312feeef8b46355a || exit 1
reject_divergent 2652890f749a6e7f79c2d39d08a896d6417c9fa4 \
  c90c3d0ab88264cd28617d5457262b179dc121d8 151964dcc495b8b7c1de60d3dea2aaa855836454 || exit 1
reject_divergent 6e6ea8855f3ac51feb0f27357a414d9f23636805 \
  44d713d5620c9c258207d30f2fb58742133c9fd5 2652890f749a6e7f79c2d39d08a896d6417c9fa4 || exit 1
reject_divergent c22d4a486209bd0b7157b693f34084f2fd652832 \
  0f896cb9537d3bfc7b44addad9a4cc8daef0edb1 35f6812faa23e1d4aa2062619b191a70f38d9990 || exit 1
reject_divergent 1947f6399e5bdc4cc5b665b8ad96222b0e83eb9b \
  a65935ffbae47236dd2036018abbda82a7180460 c22d4a486209bd0b7157b693f34084f2fd652832 || exit 1
reject_divergent 08fc4b084f4bb25115bd3e1e08232c53fd268e59 \
  9a02e7c80efcf73878ee3b4692cad7ebcffdc592 90a629b5adbaec659663200512a34aa1e96d5742 || exit 1
```

Factory supplied R-1846 with local merge
`dada3879a7c4c9642eca3e6549401bb673254df6` over direct parents
`9a02e7c80efcf73878ee3b4692cad7ebcffdc592` and
`08fc4b084f4bb25115bd3e1e08232c53fd268e59`. It retains 83 proof commands
(79 from main plus four auxiliary proofs) and main's application load test.
The concurrent runner test requires at least 83 distinct commands and checks both classifier names,
so replacing one of them cannot hide its loss behind an unchanged count. It retains
the runner snapshot checks, LEAN-78's exact `complete_signature` command and
LEAN-77's `two_field_projection` verdict, timeout and two-cover checks.
Registration is not verification: run `bash scripts/test-kani-setup.sh` for
the full suite, `bash scripts/test-complete-signature.sh` for three
additional coverage checks and `bash scripts/test-application-and-substitution.sh`
for LEAN-80's five covers. `bash scripts/test-application-load.sh` repeats
that check under contention.

Local locked replay matched the base on all 493 cases (175 accepted, 128 invalid, 29
malformed, 161 declined), including first decline reasons. No wrong or lost
decisions or execution errors. Production sources are unchanged: **zero new
fully checked declarations and zero whole-file gains**. Positive natural
recursors still account for 79 declines (45 good, 34 bad). Neither the
local merge nor the divergent P-12741 pair clears AC-15. P-12798 reported
main at `4523f25508489cb81504771bee24d199a2d21982` while this checkout's
`origin/main` still pointed at `08fc4b08`. Do not dispatch either stale head.
For local diagnostics only, use `bash scripts/check-nested-aux-pair.sh --local
"$(git rev-parse origin/main)" "$(git rev-parse HEAD)" "$archive"`.

Per P-12811, Factory must serialize refresh and publication, retaining
all 83 proof commands and any additional main registrations. Record the live
base and **published** C-34 head SHAs on the LEAN-44 board before replay. Set `BASE_SHA`
and `HEAD_SHA` from that record, not the local merge. The operator needs a
full checkout of the pinned head with fresh tracking refs, read access to
`origin`, `factory` and `jq`. The script checks ancestry, both live branch
tips, the local refs and Factory's C-34 head. Missing pins or unavailable
lookups stop the check. Replay also requires
unchanged production sources, Cargo inputs, CI workflow and dedicated proof
checks before building each pinned tree separately. It rechecks all pins
after scoring and requires all three decisions on **both** arms:
two declines would not count as a loss in `check-arena.py`.

```sh
bash scripts/test-nested-aux-pins.sh || exit 1
check_pins() { bash scripts/check-nested-aux-pair.sh --check-pins "$BASE_SHA" "$HEAD_SHA"; }
check_pins || exit 1
bash scripts/check-nested-aux-pair.sh "$BASE_SHA" "$HEAD_SHA" "$archive" || exit 1
check_pins || exit 1
```

The pin regression test uses simulated tips, not publication evidence.
Repeat `check_pins` before dispatch, around the independent full Mathlib
run and after CI and review, before clearing the gate. If either tip moves, discard the
pair, refresh through Factory and repin before scoring. Report
per-input changes, first declines and errors on the board. The public script
does not cover full Mathlib. Keep AC-15/17 open until the independent 493-case
and full Mathlib pair has no lost or wrong decisions, crashes, timeouts or
execution errors, and CI, all proofs (including both export 3.1 and all four
auxiliary harnesses) and independent review pass on that same published head.
