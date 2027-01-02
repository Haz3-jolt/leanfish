# Field-bearing structures in 3.2.0

The [shared validator](inductives.md) checks field-bearing structures.
Shared conversion uses checked metadata even outside the old unary fragment.

**Release authorization remains disabled pending independent verification.**
The integrated draft uses LEAN-12's production constant decoder and scoped
substitution. The CLI and tests run the same group checks and publication
path. No flag, input metadata or environment setting selects the rule.

- AC-1: Accept renamed multi-universe, multi-field and checked-application
  structures, reject forged results, signatures and rules, decline unresolved
  conversion. Test: `bash scripts/check-structures.sh`
- AC-2: Check production formation, universes, annotations and argument order, retain all proof
  gates and verify rollback against the entire prior map. Test: `bash scripts/test-kani-setup.sh` and `structures::general_structures` in `bash scripts/check-structures.sh`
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

`inductive/formation.rs` uses the [product checker](products.md) to check
parameters and fields in order, including references to earlier fields and
previously checked constants at the declared universe arity. For a checked
safe identity `fun (x : Sort u) => x`, the checker validates the application
before using the argument. Only checked `outParam` and `semiOutParam`
annotations are stripped when reconstructing generated binders. A matching
name or signature alone cannot justify this conversion. Replacing `markType`
with a checked [opaque declaration](opaque.md) prevents this reduction in `Mixer`.
`Delayed` tests
unfolding through `relay` and `markType`. `selection` tests an equation
using the second projection of `Duo`; changing the return type of `choose`
is rejected by both the release checker and pinned Lean.

Product formation uses `imax`. For a predicative structure each field's
sort must be at most `r` in the declared universe scope, even if `r` can
be zero. The [shared elimination restrictions](inductives.md#semantic-boundary)
apply independently. Excess product or group work declines.

For large elimination, `Decoder::recursor_target` derives `v` from the
family's universe parameters: take the first unused root string name in
`u`, `u_1`, `u_2`, … and require the recursor list to be exactly `v`
followed by the family list. An absent canonical name is not permission to
skip to a later suffix. A fresh but different target is invalid even if
both motives use it consistently. `schema.rs` checks each family and
constructor occurrence at the exact ordered formal universes. It checks
both copies of the motive and minor, the major and result, and the rule down
to its final application. The constructor's field annotations must reappear
with every parameter occurrence shifted by one under the motive and two
under the motive and minor. References to earlier fields and local binders
keep their relative positions. For example, each arrow of a homogeneous
field `A → … → A` raises the index of `A` by one, starting at 0 in the
constructor, 1 in the minor and 2 in the rule for the unary fragment.
Family and recursor metadata retain the checked RHS ID, not permission
to execute arbitrary code.

## Publication and downstream use

The decoder retains safety, recursion and elimination flags. The 3.2 decoder
resolves constant names and universe arguments into the arena. `check_structure`
validates group relationships before `check_semantics` derives the rule.
Only then does the decoder return a `CheckedGroup`. After validating a
family, the general validator packs its checked family signature, constructors
in tag order and recursor together. Before inserting anything, `publish`
checks for duplicate canonical names within the group and collisions with
the single `Declarations` map. A collision on the last member leaves the
whole map unchanged. [Projection typing](projections.md) requires the verified
family entry with one constructor and no indices, not just a projection flag
or the matching metadata stored on the recursor. A general structure uses the non-executing `Direct`
descriptor unless it qualifies for a more specific adapter.

The compact checker declines structure elimination without consuming frames.
The [scoped checker](conversion.md) checks the recursor application against
its instantiated type and uses the validated constructor and rule for iota.
The `Direct` marker alone never authorizes a step. Projection and
eta also require the respective flags on the validated family.

### Historical unary fragment

Before shared conversion, the definition path in `kernel::infer` dispatched on the checked recursor
descriptor before taking arguments. An enumeration descriptor stores its
constructors in tag order, including an empty sequence for an empty family.
The [enumeration path](enumerations.md) takes a motive, one minor per
constructor and a major. [Indexed computation](indexed.md) runs before
ordinary definition inference. Ordinary inference declines indexed, general structure and
[direct recursive elimination](recursive.md) without consuming frames.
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
signatures. The Magma prefix checks `Exists` at 54 and the binary structure
at 91; a separate synthetic test removes `Exists` to mutate the binary field.

R-873 ran the pinned differential and locked release on NBox (`u`), Parcel,
Mixer and Couplet (`u_1`), and Collision (`u_2`, since the family binds both
`u` and `u_1`). Both accepted every control and rejected all five changes of
the root target name to `freshTarget`, leaving all references consistent.
`generated_structure_targets` checks no publication on the first group;
`general_structures` checks that the Mixer mutation preserves the prior definition.

Kani checks `motive_universes` (two family levels, zero to three supplied
levels, arbitrary name IDs and presence of each candidate),
`field_parameters` (0–4 parameters, 0–6 intervening binders,
arbitrary indices) and `telescope_arguments` (0–4 arguments at offsets 0–5),
`lifted_field` (0–4 arrows at offsets 0–2), the standalone unary `structure_rule`,
`structure_formation` (production telescope walk for two direct fields,
scoped binding selection and field admission on normalized ranks 0–2),
`schema::proofs::structure_rule` (two fields,
five name/level slots, sixteen variable slots, parameter mismatch and swapped
computation) and `kernel::structure::structure_application`
(arbitrary indices, minor signatures up to length three and payload signatures
up to length two, exact comparison and result lowering). The two-field rule
uses `first_minor`, `Terms::instance`, slot relocation, variable checks and
`Terms::rule_application` from the release path. Its covers include isolated
bad lifts on the second minor and rule binders. It supplies the resolved
spines, context and field layout rather than proving their extraction.
The standalone schema is not a second acceptance path. These are bounded
checks, not proofs of decoding, map publication, full inference,
arbitrary graph shapes or consistency. All earlier proof gates remain required.

## LEAN-55 enumeration refresh

R-915 compared locked release builds of `69dfb2566ac55bd140d53bfcf5806e053701fe56`
and its scratch merge into `2449d6a7e6ceeaece850224ec2636e62d9e661e2`.
Empty types and enumerations, indexed reflexivity and field-bearing structures
share the generated motive universe check. The pinned Lean differentials
retain the consistent target rename rejections for all three paths.

| cb9adefe | Valid accepted / 258 | Invalid rejected / 235 | Declines | Parsed | Verified declarations | Groups |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Enumeration base | 43 | 57 | 393 | 36,541 | 1,677 | 457 |
| Scratch merge | 52 | 58 | 383 | 40,059 | 2,205 | 620 |

**Complete decisions:** 100 → 110 across 493 pairs, no losses, wrong decisions
or errors. New accepts: renovation 055, 057, 072, 116 and 125; tutorial 038,
040, 059 and 060. New rejection: renovation 074. Both builds accept KEq and
eqType and reject LEqNoK.

**Prefix only:** `frozen_progress` reports 76 continuing declines advanced
in parsed records, verified declarations and first stop position. The other
307 were unchanged on those measures. First stops at `inductive` fell from
290 to 207; `proj` rose from 3 to 61, `def` from 63 to 74 and `thm` from 6
to 10. The private Mathlib input was not mounted. AC-3 remains on hold for
independent replay of both locked revisions, including real Mathlib first
blockers and parsed and verified counts.

## LEAN-55 indexed refresh

R-896 compared locked release builds of `df458343660e55a3e19f1ae98e76c0944fe8c94f`
and the scratch merge of that revision into `df717dbfb7b64e9190e2405f754a6fe9aa18148c`.
Both run the indexed validator before the nonindexed structure guard. The merge
uses one generated target check for both schemas.

| cb9adefe | Valid accepted / 258 | Invalid rejected / 235 | Declines | Parsed | Verified declarations | Groups |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Indexed base | 35 | 45 | 413 | 31,491 | 1,112 | 296 |
| Scratch merge | 40 | 46 | 407 | 34,175 | 1,520 | 423 |

**Complete decisions:** 80 → 86, no losses, wrong decisions or errors in
493 pairs. New accepts: renovation 116 and 125, tutorial 040, 059 and 060.
New rejection: renovation 074. Both builds accept KEq and eqType and reject
LEqNoK, restoring the three decisions lost on the stale head below.

**Prefix only:** the last three columns are separate `frozen_progress`
diagnostics. Of 407 continuing declines, 61 advanced in parsed records,
verified declarations and first stop position; the other 346 were unchanged
on those measures. First stops at `inductive` fell from 349 to 291, while
`proj` rose from 3 to 52, `def` from 30 to 32 and `thm` from 2 to 3.
The private Mathlib stream was not mounted. AC-3 remains on hold for the
independent locked replay of both published revisions on all 493 cases and
real Mathlib, including first blockers and diagnostic counts.

## LEAN-55 preliminary local comparison

R-830 compared `cargo build --release --locked` at assigned base
`b37515c42d91e0429aa40bd0c4c8094259c0a54d` and the unstaged implementation
on that base. R-873 repeated this comparison on the corrected worktree and
also compared against `63544268a2e4e7f2e3dacbbdf3881c4913ee335d`:
all 493 verdicts and decline reasons were unchanged from that reviewed head.
The pinned differential regenerated Mixer, Couplet, Crate,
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
Eight still-declined inputs advanced. The three additional expression stops
are all `proj`: `good/perf/app-lam.ndjson` moved from HAdd at 132 (five
checked signatures) to 139 (eight), `good/perf/proj-app-lazy-delta.ndjson`
from 119 to 125 (five to eight), and `good/tutorial/084_Prod.snd.ndjson`
from 64 to 70 (zero to three). Both builds stop
at indexed Eq at 122 in the regenerated Zero/Add/Eq fixture (six checked).
The assigned base predates indexed dispatch. Neither input is full Mathlib;
its private stream was unavailable locally. Per P-5222, after the indexed
checker lands, the operator must repeat the 493 pairs and both private
Mathlib measurements on the refreshed base and published integrated head.
These local results do not satisfy that gate. Per P-5601, AC-3 remains open:
neither the moved-base measurements nor the scratch integration identifies
the required post-refresh pair. The provider publishes the corrected SHA
after handoff; the private operator must lock both revisions before replay.

### Moved-base hold

P-5654 compared the newer indexed base
`df458343660e55a3e19f1ae98e76c0944fe8c94f` with the stale reviewed head
`63544268a2e4e7f2e3dacbbdf3881c4913ee335d`. Across 493 inputs this was
80 → 83 correct (six gains, **three losses**, no wrong decisions or errors).
Neither the R-873 base nor its corrected worktree contained `src/export/indexed.rs`.
The release prefix probe and separate local counter runs found these same
stops on both local trees:

| Lost decision | First blocker | Parsed | Verified |
| --- | --- | ---: | ---: |
| `renovation/040_KEq` (accept) | 60 `inductive` KEq, structure shape | 60 | 0 |
| `renovation/043_LEqNoK` (reject) | 60 `inductive` LEqNoK, structure shape | 60 | 0 |
| `tutorial/043_eqType` (accept) | 60 `inductive` Eq, structure shape | 60 | 0 |

All three groups have an index and no fields. P-5693 reports that indexed
dispatch restored all three in a scratch integration. The provider refresh
must retain indexed dispatch ahead of structures and independently verify
these decisions; this is not evidence of zero losses against the live base.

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

The structure-only release probe accepted prefixes through Zero at 43 and Add
at 81. With [indexed reflexivity](indexed.md), `semantic_frontier` now checks
nine signatures at 122 and verifies that a forged indexed rule leaves the six
prior entries unchanged. No benchmark names or positions enter the checker.

## Independent operator replay

Record both published SHAs. Use their separate locked release binaries as
`base` and `head`, the frozen archive as `archive` and the full Mathlib
NDJSON as `mathlib`. Use absolute paths for the archive, binaries and
Mathlib stream. Run the counter diagnostics in **each** corresponding
checkout (`base_tree`, `head_tree`), not twice in the head checkout.

```sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
for binary in "$base" "$head"; do
    status=0
    "$binary" < "$mathlib" || status=$?
    printf '%s full Mathlib exit=%s\n' "$binary" "$status"
    bash scripts/check-structures.sh --frontier "$mathlib" "$binary"
done
mkdir -p target/frozen
tar xzf "$archive" -C target/frozen
find target/frozen -name '*.ndjson' -type f | bash scripts/replay-inputs.sh > target/frozen/inputs
counts() { cargo test --manifest-path "$1/Cargo.toml" --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture; }
for tree in "$base_tree" "$head_tree"; do
    git -C "$tree" rev-parse HEAD
    counts "$tree" < target/frozen/inputs
    printf '%s\n' "$mathlib" | counts "$tree"
done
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
