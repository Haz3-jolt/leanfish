# One-field structures: test-only integration

**Release authorization is disabled.** P-3414 and P-3558 keep T-222 prerequisite-only.
Provider merge `b0cdd7504996` includes `3357e9e31cf7` but not landed LEAN-12
constants or scoped substitution. The wire checks run in the default decoder;
structure semantics and publication remain test-only. There is no CLI flag,
input metadata or runtime environment setting to authorize a structure.

- AC-1: `cargo test --locked --lib structures::` exercises the typed decoder,
  semantic checks, shared declaration table, rollback and clean EOF.
- AC-2: `bash scripts/check-structures.sh` regenerates the Lean differentials.
  `bash scripts/check-proof.sh` runs all implementation harnesses.
- AC-3: `cargo test --locked --test structures` checks the release boundary.
  The paired executable replay and prefix counters below measure coverage.

## Rule

The 3.2 decoder requires the complete group, type, constructor, recursor and
rule objects. Missing, null, duplicate, unknown or mistyped fields are malformed.
`hasEta` and `hasProjections` are required booleans, not evidence of formation
or elimination. The rollback test mutates each object of the second group and
compares the entire declaration table with the first group's checked prefix.
The projected CLI cases also exercise this boundary without enabling constants.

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

## Publication and downstream use

The decoder retains safety, recursion and elimination flags. The test path
resolves constant names and universe arguments into the arena. `check_structure`
validates group relationships before `check_semantics` derives the rule.
Only then does the decoder return a `CheckedGroup`. Its `publish` preflights
all three canonical names against the same `Declarations` used by definitions
and theorems in `check_records`, then extends it once. A failed check or
collision cannot leave a member behind. This assumes ordinary infallible
map insertion after preflight, not recovery from allocation failure. Member
types are arena references, not invented theorem proofs.

Only a checked recursor signature carries the family, constructor and field
arity. The test-only definition path in `kernel::infer` consumes exactly four
arguments for the following restricted application, with `A` and `B` local
type variables, `A : Type u`, `B : Sort v`, and a **direct** field (`n = 0`):

```text
rec.{v,u} A (fun (_ : T.{u} A) => B) minor (make.{u} A payload) : B
```

The monomorphic case omits the family level and uses `u = 0`. The caller's
`Scope` checks both sorts, including the successor on the parameter. The two
instances must have the certified heads, identical universe argument IDs
and the same parameter variable. This may decline equivalent level syntax.
Ordinary inference independently checks `minor : A → B` and `payload : A`;
neither can recursively invoke this special case. The motive's result index
is lowered by one outside its lambda. The existing definition checker compares
the whole inferred signature with the declared type before publication.
This does not implement general dependent application, delta/iota reduction,
projection, recursive or indexed groups, or unrestricted constant references.

## Evidence and limits

R-554 ran `bash scripts/check-structures.sh` on the refreshed checkout.
It passed with Lean v4.38.0-rc1 (`4b0b4e96`,
lean4export 3.2.0). The CI `check` job installs this toolchain with elan
and runs the no-argument script in addition to the optimized fixture tests.
The script checks the full Lean commit, uses `leanexport` from the same
installation as `lean` on `PATH`, compiles
`tests/fixtures/Structures.lean` including both `rfl` examples, compares both
exports byte-for-byte and requires **both** `BadStructures.lean` diagnostics:
nonpositive occurrence in `Hidden.mk` and invalid universe in `Small.mk`.
The definitions are `noncomputable` because Lean's code generator does not
compile direct recursor use. The Rust checker consumes the export, never the
Lean exit code or diagnostics.

`structures.ndjson` checks 138 parsed records through EOF: six members of
`Parcel` and `Combine`, then `unpack` at 105 and `prefer` at 138. The latter
returns a distinct type in a different universe. Mutations of universe slots,
motive, branch, payload, constructor, recursor and declaration type must not
publish the affected definition. `bash scripts/check-structures.sh --fixtures`
runs optimized Rust tests and the release prefix regressions, not the Lean
differential.

`nbox.ndjson` and `magma.ndjson` are unedited prefixes of the frozen archive:
`good/renovation/101_NBTree.ndjson` through 41 and
`good/perf/magma-list-deep-n21.ndjson` through 91. NBox publishes three
signatures. The Magma prefix stops on `Exists` at 54; a separate synthetic
test removes that record to mutate the binary field. The checker never skips it.

Kani checks `lifted_field` (0–4 arrows at offsets 0–2), `structure_rule`
(fixed shared direct-field graph, six name/level and twelve variable slots,
optionally swapped computation) and `kernel::structure::structure_application`
(arbitrary indices, minor signatures up to length three and payload signatures
up to length two, exact comparison and result lowering). These are bounded
implementation checks, not proofs of decoding, map publication, full inference,
arbitrary graph shapes or consistency. All earlier proof gates remain required.

## Frozen comparison and hold

R-554 compared separate locked release builds of base
`3357e9e31cf776a44a87d69b80680e2bfba63657` and the working tree on provider
merge `b0cdd7504996bd1200ede4a091f343ae53cbbdc7` with the test-only counter
fix. The merge includes that base, unlike the earlier P-3075 comparison.
These are **local prerequisite results**, not independent measurements of
an integrated LEAN-12 base or the next published SHA.

| cb9adefe, 493 inputs | Valid accepted / 258 | Invalid rejected / 235 | Declines | Gained / lost / wrong / errors |
| --- | ---: | ---: | ---: | ---: |
| Base `3357e9e31cf7` | 30 | 20 | 443 | — |
| R-554 release vs base | 30 | 20 | 443 | 0 / 0 / 0 / 0 |
| R-554 test-only vs release | 31 | 39 | 423 | 20 / 0 / 0 / 0 |

All release outcome categories matched. Test-only gains include one
valid structure and 19 rejections by existing group validation now reachable
past constants. They are **not** additional release decisions.

`frozen_progress` counts successfully decoded typed lines separately from
entries actually published. A group contributes three declarations, not one.
Each input starts empty. The one-based physical position advances on read,
even when the version decoder declines before producing a typed line.
`v31_decline_before_decode` checks that a 3.1 inductive after the identity
theorem stops at record 13 with 12 parsed records and one verified declaration.

| Mode | Parsed lines | Verified declarations | Of which structure members | First unsupported record tags |
| --- | ---: | ---: | ---: | --- |
| Base and R-554 release (each) | 7,170 | 65 | 0 | 438 const, 3 letE, 1 def, 1 axiom |
| R-554 test-only | 21,222 | 79 | 12 | 398 inductive, 14 def, 4 thm, 3 letE, 2 axiom, 1 natVal, 1 proj |

First unsupported positions range from 5 to 115 by default and 5 to 204
in test-only mode. To cross-check the default counts, R-554 also replayed
successive prefixes against each release binary until its first error other
than `no checked declaration`. Count only accepted `def` and `thm` prefixes
as verified, and exclude unreadable or unparseable lines from parsed counts.
Neither binary reached a successful group. To reproduce the paired verdicts
and the refreshed head's counters, supply the two release executables and the
frozen archive. The diagnostic prints each first unsupported record and tag.

```sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
mkdir -p target/frozen
tar xzf "$archive" -C target/frozen
find target/frozen -name '*.ndjson' -type f | cargo test --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

P-3412 independently compared the same base with published prerequisite head
`cc4d649832188848d66d0b5edaf639c6a07e1cba`. R-602 reproduced the results with
locked release builds of those revisions: 30 valid accepts, 20 invalid rejects,
443 declines and zero gains, losses, wrong answers or errors across 493 cases.
The separate local `frozen_progress` test reproduced the two counter rows
above. These are not counters reported by either release executable.

**Full Mathlib was not mounted in R-602.** P-3412 reported an expression
decline for both revisions, not a record number, variant, parsed count or
verified count. The following R-554 measurements are only for the regenerated
Lean export `zero-add-eq.ndjson`:

| Mode | Parsed records | Verified declarations | First unsupported record and variant |
| --- | ---: | ---: | --- |
| Both release binaries | 12 | 0 | 12 `const` |
| Test-only | 122 | 6 | 122 `inductive` (indexed Eq) |

Neither release binary reaches Zero or Add: each reports no checked
declaration through record 11 and declines the expression at 12.
`semantic_frontier` reads the actual stop tag. The prerequisite path checks three
members at 43 (Zero), six at 81 (Add), then checks that the indexed group
leaves all six signatures unchanged. No benchmark names enter the checker.

## Operator replay after integration

Wait for LEAN-12 to land and the provider to refresh #19. After production
integration, record the exact published base and head SHAs and use their
separate release executables for the independent paired replay:

```sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
bash scripts/check-structures.sh --frontier "$mathlib" "$base"
bash scripts/check-structures.sh --frontier "$mathlib" "$head"
```

`--frontier` runs only the supplied executable on successive physical prefixes
of the export. It continues past silent success and the EOF-only `malformed:
no checked declaration` response. It reports accepted inductive prefix
positions and the first unsupported record (one-based), variant and reason.
Rejections, unexpected exits and timeouts fail the probe. Use this for early
stops, not timing: each prefix is checked from scratch. On the regenerated
fixture both R-602 binaries stopped at 12 `const`. The separate 3.1 regression
stops at 13 `inductive` even though the typed decoder parsed only 12 records.

The CLI exposes neither typed decode counts nor the declaration table, so
the probe prints `parsed=unavailable verified=unavailable`. Do not substitute
prefix lengths or group sizes for these counts. The integrated replay still
needs production counters, actual Zero/Add progress on full Mathlib and all
four decision deltas. Nine other large valid inputs remain unmeasured. Keep
authorization off pending integration, independent review, paired evidence,
proofs, Lean differentials and CI.
