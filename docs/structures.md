# Field-bearing structures in 3.2.0

The release checker can validate structures with multiple parameters,
universes and fields. [Group validation](../src/export/structure.rs) and
[publication](../src/lib.rs) run on the normal stdin path. Checking a
structure declaration is different from reducing its recursor or projecting
a field. Only a narrow [recursor application](#publication-and-downstream-use)
is supported; [projection expressions](projections.md) still decline.

## Rule

The 3.2 decoder requires the complete group, type, constructor, recursor and
rule objects. Missing, null, duplicate, unknown or mistyped fields are malformed.
`hasEta` requires `hasProjections`; neither flag authorizes computation.
The rollback test mutates each object of the second group and
compares the entire declaration table with the first group's checked prefix.
The CLI tests exercise both unmodified exports and malformed variants.

Require [`Inductive::check_structure`](inductives.md) first, including ownership,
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

Run `bash scripts/check-structures.sh` with the [pinned Lean distribution](../tests/fixtures/README.md)
on `PATH` (Lean v4.38.0-rc1, lean4export 3.2.0).
The CI `check` job installs this toolchain with elan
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

The differential compares NBox (`u`), Parcel, Mixer and Couplet (`u_1`),
and Collision (`u_2`, since the family binds both `u` and `u_1`). Lean and
the locked release must accept each control and reject changing its root
target name to `freshTarget`, even with consistent references.
`generated_structure_targets` checks no publication on the first group;
`general_groups` checks that the Mixer mutation preserves the prior definition.

Kani checks `motive_universes` (two family levels, zero to three supplied
levels, arbitrary name IDs and presence of each candidate),
`field_parameters` (0–4 parameters, 0–6 intervening binders,
arbitrary indices) and `telescope_arguments` (0–4 arguments at offsets 0–5),
`lifted_field` (0–4 arrows at offsets 0–2), `structure_formation` (production
telescope and sort checks for two direct fields, using ranks 0–2 and numeric
`imax` rather than testing normalization), `structure_rule` (two fields,
five name/level slots, sixteen variable slots, parameter mismatch and swapped
computation) and `kernel::structure::structure_application`
(arbitrary indices, minor signatures up to length three and payload signatures
up to length two, exact comparison and result lowering). `structure_rule`
uses the production constant universe comparison and annotation traversal;
its covers include isolated bad lifts on the second minor and rule binders.
The graph supplies already resolved names and shares the motive and minor.
These are bounded
implementation checks, not proofs of decoding, map publication, full inference,
arbitrary graph shapes or consistency. All earlier proof gates remain required.

## Reading a structure replay

The mixed `zero-add-eq.ndjson` regression illustrates the difference between
a checked prefix and a verdict. Run `bash scripts/check-structures.sh --fixtures`:
the release binary accepts prefixes ending at records 43, 81 and 122 and
accepts the complete fixture. The first two groups are structures. The
third depends on [indexed reflexivity](indexed.md), not a generalization of
the structure rule. `semantic_frontier` checks that a forged indexed rule
leaves the prior entries unchanged.

To reproduce a historical local comparison, run `cargo build --release --locked`
with Rust 1.100.0 in separate checkouts of
`69dfb2566ac55bd140d53bfcf5806e053701fe56` (base) and
`1165522a5694319b3ed1bb3f015e2d4b005d6dbe` (merge). Use the replay below
with the [frozen `cb9adefe` archive](performance.md#local-arena-replay),
skipping the Mathlib commands.

Of 258 inputs labeled good, the base accepted 43 and the merge accepted 52.
Of 235 labeled bad, rejections rose from 57 to 58: `invalid:` rose from 29
to 30 and `malformed:` stayed at 28. Declines fell from 393 to 383 of 493.
Comparing `frozen_progress` by file path, 76 of those 383 had a higher
`parsed` count on the merge. They still had no verdict. Earlier one-field
and intermediate comparisons are archived at
`eef75463ee4932f5950d07bb4b23786732f87c82:docs/structures.md`.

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
counts() { cargo test --manifest-path "$1/Cargo.toml" --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture; }
for tree in "$base_tree" "$head_tree"; do
    git -C "$tree" rev-parse HEAD
    find "$PWD/target/frozen" -name '*.ndjson' -type f | counts "$tree"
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
Record all gains, losses, wrong answers and errors. Compare the full Mathlib
stream separately from the [downloadable subset](performance.md#local-arena-replay).
