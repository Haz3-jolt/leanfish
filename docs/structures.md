# One-field structures: isolated validation, not authorization

R-82 starts at `4fb59ee`, before the reviewed group and constant interfaces.
`src/export/structure.rs` is compiled by tests only. The release decoder still
declines; no record can reach this checker or publish a member in that binary.
This is prerequisite evidence, not a soundness claim or a gate waiver.

- AC-1: Derive formation, elimination and the rule; preflight all three names
  before extending the supplied map. Test: `cargo test --locked --test structures`
- AC-2: Exercise actual exports, malformed references, a concealed negative
  occurrence and downstream universe instantiation against the reviewed code.
  Test: `bash scripts/check-structures.sh`
- AC-3: Keep the public decision disabled; report prefix progress separately
  from paired release verdicts. Test: `cargo test --locked --test structures structure_authorization_is_disabled`

## Rule

Require LEAN-11's `Inductive::check_structure` first, including ownership,
nonanonymous canonical names, telescope lengths, level lists, rule count and
references. Require one type, one constructor, one recursor and one rule.
Reject unsafe modes, recursion, indices, nesting, Prop and K elimination from
this fragment. No use of eta, projection metadata, or recursor code as evidence.
The projection to `Node` distinguishes `Type 0` (no level argument) from
`Type u` (exactly one declared level parameter); `Sort v` uses the fresh
leading recursor level. Other levels or terms have no matching view.

For a parameter `A : Type u`, define `F₀(A) = A` and
`Fₙ₊₁(A) = A → Fₙ(A)`. The constructor determines `n`. Require exactly:

```text
T    : (A : Type u) → Type u
make : (A : Type u) → Fₙ(A) → T A
M    := (t : T A) → Sort v
B    := (x : Fₙ(A)) → motive (make A x)
rec  : (A : Type u) → (motive : M) → B → (t : T A) → motive t
rhs  := fun (A : Type u) (motive : M) (minor : B) (x : Fₙ(A)) => minor x
```

`Fₙ` stays in `Type u` by product formation. Each arrow raises the required
de Bruijn index of `A` by one. The three starting offsets are 0 (constructor),
1 (minor) and 2 (rule). No constant is permitted anywhere in the field,
including negative positions. The two group-local references are matched by
name, level and argument in their exact positions. No general forward lookup
is needed. The RHS is checked down to its annotations and final application,
then discarded. It cannot install arbitrary reduction code.

`Group::check` returns an opaque `CheckedGroup` only after all matches succeed.
`publish` consumes it, checks collisions before mutation, and extends a supplied
map with the three signatures. This assumes a stable backward-only arena,
canonical resolved references and an infallible signature conversion. Test
maps are not a declaration environment for the kernel. On provider refresh,
bind the resolver and flags to the typed decoder directly, use the single
LEAN-12/14 checked map and EOF policy, and validate downstream term typing
before enabling authorization. Do not synthesize theorem values for members.

## Evidence and limits

`bash scripts/check-proof.sh` runs Kani on the implementation in
`src/export/structure/schema.rs`. `lifted_field` checks arbitrary indices for
0–4 arrows at each offset against the pointwise index specification.
`structure_rule` fixes a shared, zero-arrow syntax graph, varies six name/level
slots and twelve variable slots and swaps the final application. It checks
equivalence with the expected assignments. Both passed with both cover goals
each. Neither proves unbounded formation, arbitrary graph shapes, decoding,
map publication, general iota reduction or consistency.

The two checked-in Lean 3.2.0 export prefixes are byte-for-byte extracts from
the public `cb9adefe` archive, not regenerated from `Structures.lean`:

```bash
archive=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
tar xOf "$archive" good/renovation/101_NBTree.ndjson | sed -n '1,41p' | cmp - tests/fixtures/nbox.ndjson
tar xOf "$archive" good/perf/magma-list-deep-n21.ndjson | sed -n '1,91p' | cmp - tests/fixtures/magma.ndjson
```

`NBox` has a direct field. `Magma` has a polymorphic binary field; it follows
an unsupported `Exists`. The fixture test inspects the last group in isolation;
the prefix diagnostic **never** skips an unsupported group. The ordinary test
fixture reader assumes these fixed exports and is not an input validator.
`scripts/check-structures.sh` instead assembles the reviewed `ae636c89` and
`819de3d1` Git objects under ignored `target/`, adding a test-only level
accessor and modules. The probe rechecks group relationships and reads safety
flags separately because that decoder discards them. It uses `Scope::with_arguments`
and `context::apply` to check `Magma.{0} Prop : Type` and reject `Magma.{0} Type`,
then instantiates checked constructor and recursor signatures, checks the
resulting domain sort and rejects missing arguments. No other branch changes.

Pending operator differential with the fixture README's Lean v4.38.0-rc1:

```bash
set -eu
mkdir -p target
lean -R tests/fixtures -o target/Structures.olean tests/fixtures/Structures.lean
LEAN_PATH=target leanexport Structures -- Parcel Combine unpack > target/structures.ndjson
bash scripts/check-structures.sh target/structures.ndjson
if lean tests/fixtures/BadStructures.lean >target/bad-structures.log 2>&1; then exit 1; fi
grep 'BadStructures.lean:.*error:' target/bad-structures.log
```

Expect `Parcel` and `Combine` to yield six signatures, then a decline at the
definition. Lean should check the `unpack` computation by `rfl` and reject
`Hidden` (negative field) and `Small` (oversized field). Check both diagnostics.
The Rust release does **not** yet check the downstream definition. The source
differential was not run here; the pinned Lean installation was unavailable.

## Release comparison

Local `4fb59ee` vs this checkout, locked release builds, using
`python3 scripts/check-arena.py "$archive" "$base" "$head"`: 493 cases,
0/258 valid accepted, 5/235 invalid rejected, 488 declines on both. Zero
gained, lost, wrong, errors or timeouts. First declines: 414 expression,
70 declaration, 2 version, 1 axiom, 1 product domain. A local counter at
`next_record` success versus `check_theorem` success, cross-checked against
the release exits and stderr, counted **6,507 decoded records, 2 verified
theorems, 0 verified structure members** across the archive. The first
unsupported record ranged from 1 to 607 across declining inputs.

Separate diagnostic only: taking the transitive name, level and expression
dependencies of `good/init-prelude.ndjson` groups at records 306, 7618 and
459, reindexing in dependency order for Zero, Add, Eq, the isolated probe
completed 126 records, verified six signatures and declined at slice record
127 (indexed group). This is **not** a full Mathlib result.

Full Mathlib was not mounted. Operator P-379 reports that `ae636c89` stops
at record 43 (Zero); Add is at 81, indexed Eq at 122. Run
`bash scripts/check-structures.sh "$mathlib"` for the isolated prefix, then
repeat the paired archive and full release runs on the actual refreshed
draft. Nine larger valid cases, refreshed attribution, the full Mathlib
counts, independent review and CI remain pending.
