# Field-bearing structures in 3.2.0

**Release authorization remains disabled pending independent verification.**
The integrated draft uses LEAN-12's production constant decoder and scoped
substitution. The CLI and tests run the same group checks and publication
path. No flag, input metadata or environment setting selects the rule.

- AC-1: Accept renamed multi-universe, multi-field and checked-application
  structures, reject forged results, signatures and rules, decline unresolved
  conversion. Test: `bash scripts/check-structures.sh`
- AC-2: Check the production lookup and argument order, retain all proof
  gates and verify rollback against the entire prior map. Test: `bash scripts/test-kani-setup.sh` and `structures::general_groups` in `bash scripts/check-structures.sh`
- AC-3: Compare all frozen decisions and the separate Mathlib first stop on
  both locked releases, with diagnostic counts as described under independent
  operator replay. Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and `bash scripts/check-structures.sh --frontier "$mathlib" "$binary"` for each binary

## Rule

The 3.2 decoder requires the complete group, type, constructor, recursor and
rule objects. Missing, null, duplicate, unknown or mistyped fields are malformed.
`hasEta` requires `hasProjections`; neither flag authorizes computation.
The rollback test mutates each object of the second group and
compares the entire declaration table with the first group's checked prefix.
The CLI tests exercise both unmodified exports and malformed variants.

Require LEAN-11's `Inductive::check_structure` first, including ownership,
nonanonymous canonical names, telescope lengths, level lists, rule count and
references. Require one type, one constructor, one recursor and one rule.
Reject unsafe modes, recursion, indices, nesting, Prop and K elimination from
this fragment. No use of eta, projection metadata, or recursor code as evidence.
Require at least one field. Write `P` for the ordered type parameters and
`X` for the ordered constructor fields. The family fixes the parameter
domains and final sort; its constructor repeats these parameters. The
constructor fixes the field types. In the following schema, each use of
`P` or `X` denotes the entire telescope or its variables, in order:

```text
T    : P → Sort r
make : P → X → T P
M    := (t : T P) → Sort v
B    := X → motive (make P X)
rec  : P → (motive : M) → B → (t : T P) → motive t
rhs  := fun P (motive : M) (minor : B) X => minor X
```

`formation.rs` normalizes levels in the declared scope. A parameter domain
must be a sort, or a sort passed to a previously checked safe definition
whose body is exactly `fun (x : Sort u) => x`. Instantiate `u` in the
caller's scope and require that the argument's type has that level. Only
then may the recursor repeat the wrapped annotation or use its argument.
A matching name or signature alone cannot justify this conversion.

Field types may be parameters, sorts, nondependent products or previously
checked constants applied to type arguments. Instantiate the earlier
signature at exactly its declared universe arity, checking each argument's
inferred sort against a literal sort domain, and require a final sort.
No current member is provisionally available. Variable lookup skips earlier
fields and intervening products, so it cannot depend on their values.
The field traversal declines beyond depth 64 or 4,096 inference visits
per group. Product formation uses `imax`; require `imax r 1 = r` (hence
`r ≥ 1`) and `imax fieldSort r = r` for every field. Inconclusive level
comparisons decline. This excludes potentially propositional families.

`schema.rs` checks each family and constructor occurrence at the exact
ordered formal universes. `v` is the fresh leading recursor level. It checks
both copies of the motive and minor, the major and result, and the rule down
to its final application. The constructor's field annotations must reappear
with every parameter occurrence shifted by one under the motive and two
under the motive and minor. This uniform shift is valid because formation
excludes field-local dependencies. The rule is discarded after validation.

## Publication and downstream use

The decoder retains safety, recursion and elimination flags. The 3.2 decoder
resolves constant names and universe arguments into the arena. `check_structure`
validates group relationships before `check_semantics` derives the rule.
Only then does the decoder return a `CheckedGroup`. After validating a
family, a validator passes its checked family signature, constructors in
tag order and recursor to `CheckedGroup::new`. This gives a group with
two more signatures than constructors. Before inserting anything, `publish`
checks for duplicate canonical names within the group and collisions with
the single `Declarations` map. A collision on the last member leaves the
whole map unchanged. The structure validator still requires one constructor.
The shared batch representation grants no additional semantic acceptance.

The definition path in `kernel::infer` dispatches on the checked recursor
descriptor before taking arguments. An enumeration descriptor stores its
constructors in tag order, including an empty sequence for an empty family.
Enumeration elimination and [direct recursive elimination](recursive.md)
return unsupported without consuming frames.
General structure elimination also declines, before consuming arguments.
Only the original single parameter, single field fragment, with a checked
field arity for `A → … → A`, consumes exactly four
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

Kani checks `field_parameters` (0–4 parameters, 0–6 intervening binders,
arbitrary indices) and `telescope_arguments` (0–4 arguments at offsets 0–5),
`lifted_field` (0–4 arrows at offsets 0–2), `structure_rule`
(fixed shared direct-field graph, six name/level and twelve variable slots,
optionally swapped computation) and `kernel::structure::structure_application`
(arbitrary indices, minor signatures up to length three and payload signatures
up to length two, exact comparison and result lowering). These are bounded
implementation checks, not proofs of decoding, map publication, full inference,
arbitrary graph shapes or consistency. All earlier proof gates remain required.

## LEAN-55 preliminary local comparison

R-830 compared `cargo build --release --locked` at assigned base
`b37515c42d91e0429aa40bd0c4c8094259c0a54d` and the unstaged implementation
on that base. The pinned differential regenerated Mixer, Couplet, Crate,
HAdd, Prod and Array. All six passed both checkers; Lean accepted Delayed
while Rust declined the extra conversion. Both rejected five Couplet
forgeries (eta without projections, nonuniform result parameter, duplicated
argument, wrong rule binder and wrong minor domain).

| cb9adefe | Valid accepted / 258 | Invalid rejected / 235 | Declines | Parsed | Verified declarations | Groups |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 33 | 44 | 416 | 23,106 | 303 | 60 |
| Local head | 38 | 45 | 410 | 23,349 | 345 | 73 |

**Complete decisions:** six gains, zero lost, wrong or errors in 493 pairs.
New accepts: renovation 116 and 125, tutorial 040, 059 and 060. New rejection:
renovation 074. Nine other large valid cases were not in the archive.

**Prefix only:** the last three columns are separate `frozen_progress`
measurements, not full decisions. First inductive stops fell from 389 to
379. Other head stops were 13 `def`, five `proj`, five `natVal`, three
`letE`, two `axiom`, two `const` and one `thm`.
In `good/perf/app-lam.ndjson` the release first stop moved from HAdd
at 132 (five checked signatures) to `proj` at 139 (eight). Both builds stop
at indexed Eq at 122 in the regenerated Zero/Add/Eq fixture (six checked).
The assigned base predates indexed dispatch. Neither input is full Mathlib;
its private stream was unavailable locally. Per P-5222, after the indexed
checker lands, the operator must repeat the 493 pairs and both private
Mathlib measurements on the refreshed base and published integrated head.
These local results do not satisfy that gate.

## Historical one-field comparison and hold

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

The release probe accepted prefixes through Zero at 43 and Add at 81.
`semantic_frontier` verifies that the indexed group leaves the six entries
unchanged. No benchmark names or positions enter the checker.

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
