# One-field structures in 3.2.0

This is the historical one-field fragment and its execution adapter. For
current formation, eta/projection restrictions and publication, see the
[shared validator](inductives.md). In particular, eta requires projections.

**Release authorization remains disabled pending independent verification.**
The integrated draft uses LEAN-12's production constant decoder and scoped
substitution. The CLI and tests run the same group checks and publication
path. No flag, input metadata or environment setting selects the rule.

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
The CLI tests exercise both unmodified exports and malformed variants.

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
is needed. Only the checked RHS ID is retained, after matching its
annotations and final application. It cannot install arbitrary reduction code.

## Publication and downstream use

The decoder retains safety, recursion and elimination flags. The 3.2 decoder
resolves constant names and universe arguments into the arena. `check_structure`
validates group relationships before `check_semantics` derives the rule.
Only then does the decoder return a `CheckedGroup`. After validating a
family, the general validator packs its checked family signature, constructors
in tag order and recursor together. Before inserting anything, `publish`
checks for duplicate canonical names within the group and collisions with
the single `Declarations` map. A collision on the last member leaves the
whole map unchanged. The structure validator still requires one constructor.
The shared batch representation grants no additional semantic acceptance.

The definition path in `kernel::infer` dispatches on the checked recursor
descriptor before taking arguments. An enumeration descriptor stores its
constructors in tag order, including an empty sequence for an empty family.
The [enumeration path](enumerations.md) takes a motive, one minor per
constructor and a major. [Indexed computation](indexed.md) runs before
ordinary definition inference. Ordinary inference declines indexed and
[direct recursive elimination](recursive.md) without consuming frames.
The structure path, with one constructor and a checked field arity, consumes exactly four
arguments for the following restricted application, with `A` and `B` local
type variables, `A : Type u`, `B : Sort v`, and a **direct** field (`n = 0`):

```text
rec.{v,u} A (fun (_ : T.{u} A) => B) minor (make.{u} A payload) : B
```

The monomorphic case omits the family level and uses `u = 0`. The caller's
`Scope` checks both actual levels in the caller after checking arity, including
the successor on the parameter. The two
instances must have the certified heads, identical universe argument IDs
and the same parameter variable. This may decline equivalent level syntax.
Ordinary inference independently checks `minor : A → B` and `payload : A`;
neither can recursively invoke this special case (`infer::<false>`). The motive's result index
is lowered by one outside its lambda. The existing definition checker compares
the whole inferred signature with the declared type before publication.
This does not implement general dependent application, delta/iota reduction,
projection, recursive or indexed elimination, or unrestricted constant references.

## Evidence and limits

R-625 ran `bash scripts/check-structures.sh` on the integrated checkout.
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

R-625 compared locked release builds of pinned `7a013c839447beb596f80df88437d1ad099d280f`
and its integration into `773207b16a36` in the scratch merge. These are local
measurements, not independent evidence on the published merge tip.

| cb9adefe, 493 inputs | Valid accepted / 258 | Invalid rejected / 235 | Declines | Gained / lost / wrong / errors |
| --- | ---: | ---: | ---: | ---: |
| Pinned base | 31 | 42 | 420 | — |
| Integrated draft | 32 | 42 | 419 | 1 / 0 / 0 / 0 |

`good/renovation/066_PBox.ndjson` moved from decline to acceptance. No earlier
decision was lost. The 23 losses seen comparing the pre-integration branch
against landed constants did not persist. Nine other large valid cases were
not available. No submission was made.

The following **diagnostic** counts are separate from executable verdicts.
The base used an instrumented copy counting typed decodes and successful map
insertions. The integrated `structures::frozen_progress` reads the decoder's
typed count and final map size, starting empty for each export. Each complete
one-field group adds three signatures. Physical positions count lines read even when
the version decoder declines before returning a typed record: the 3.1
regression stops at 13 `inductive` with 12 parsed and one verified.

| Diagnostic | Parsed | Verified declarations | Of which structure members |
| --- | ---: | ---: | ---: |
| Base, 493 inputs | 21,066 | 66 | 0 |
| Integrated, 493 inputs | 21,206 | 78 | 12 |

The draft's first unsupported variants were 398 `inductive`, 11 `def`, 3
`letE`, 2 `axiom`, 2 `const`, and one each `natVal`, `proj`, `thm`. The
diagnostic lists the physical first stop per declined export.

**Full Mathlib was not mounted.** These separate measurements use only the
regenerated Lean `zero-add-eq.ndjson` fixture:

| Build | Parsed (diagnostic) | Verified (diagnostic) | First unsupported (release prefix probe) |
| --- | ---: | ---: | --- |
| Pinned base | 43 | 0 | 43 `inductive` |
| Integrated | 122 | 6 | 122 `inductive` (indexed Eq) |

The structure-only release probe accepted prefixes through Zero at 43 and Add
at 81. With [indexed reflexivity](indexed.md), `semantic_frontier` now checks
nine signatures at 122 and verifies that a forged indexed rule leaves the six
prior entries unchanged. No benchmark names or positions enter the checker.

## Independent operator replay

Record both published SHAs. Use their separate locked release binaries as
`base` and `head`, the frozen archive as `archive` and the full Mathlib
NDJSON as `mathlib`. Run the counter diagnostics from the integrated revision.

```sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
bash scripts/check-structures.sh --frontier "$mathlib" "$base"
bash scripts/check-structures.sh --frontier "$mathlib" "$head"
mkdir -p target/frozen
tar xzf "$archive" -C target/frozen
counts() { cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture; }
find target/frozen -name '*.ndjson' -type f | counts
printf '%s\n' "$mathlib" | counts
```

`--frontier` runs only the supplied executable on successive physical prefixes.
It continues past silent success and the EOF-only `malformed: no checked
declaration` response. It reports accepted inductive prefixes and the first
unsupported record (one-based), variant and reason. Rejections, unexpected
exits and timeouts fail the probe. Use this for early stops, not timing.
The CLI does not expose counters, so the probe prints `parsed=unavailable
verified=unavailable`. Never substitute prefix lengths or estimated group
sizes. Report diagnostics separately, including unavailable base counters.
Record all gains, losses, wrong answers and errors. Keep release authorization
off pending independent replay, review, proof checks, Lean differentials and CI.
