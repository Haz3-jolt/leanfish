# Field-bearing structures in 3.2.0

The [shared validator](inductives.md) checks structures with multiple
parameters, universes and fields on the normal stdin path. After
[publication](../src/lib.rs), later declarations can use that information
for [projection typing](projections.md) and [conversion](conversion.md).
Merely declaring a structure doesn't validate a use of one of its fields.

## Rule

The 3.2 decoder requires the complete group, type, constructor, recursor and
rule objects. Missing, null, duplicate, unknown or mistyped fields are malformed.
`hasEta` requires `hasProjections`; neither flag authorizes computation.
The rollback test mutates each object of the second group and
compares the entire declaration table with the first group's checked prefix.
The CLI tests exercise both unmodified exports and malformed variants.

Require [`Inductive::check_structure`](inductives.md) first, including ownership,
nonanonymous canonical names, telescope lengths, level lists, rule count and
references. Here we focus on the large eliminator of a safe, nonrecursive
data structure without indices or nesting: one type, one constructor, one
recursor and one rule. For small elimination and families in `Prop`, see
the [general conditions](inductives.md#semantic-boundary).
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
name or signature alone cannot justify this conversion. `Delayed` tests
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

Outside the compact case below, the [scoped checker](conversion.md)
checks the recursor application against
its instantiated type and uses the validated constructor and rule for iota.
The `Direct` marker alone never authorizes a step. Projection and
eta also require the respective flags on the validated family.

### Compact unary case

When checking a definition, [`compact_recursor`](../src/kernel.rs) can
handle a fully applied recursor for a structure with a single parameter
and a single direct field. The [specialized check](../src/kernel/structure.rs)
takes four arguments, with `A : Type u` and `B : Sort v` local type variables:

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
For richer applications, including [recursive](recursive.md) and
[indexed](indexed.md) elimination, see [shared inference](products.md).

## Evidence and limits

Run `bash scripts/check-structures.sh` with the [pinned Lean distribution](../tests/fixtures/README.md)
on `PATH` (Lean v4.38.0-rc1, lean4export 3.2.0).
The [CI `tests` job](../.github/workflows/ci.yml) installs this toolchain with elan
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

The differential compares NBox (`u`), Parcel, Mixer and Couplet (`u_1`),
and Collision (`u_2`, since the family binds both `u` and `u_1`). Lean and
the locked release must accept each control and reject changing its root
target name to `freshTarget`, even with consistent references.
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

Use Python 3.10 or newer and record both published SHAs. Use their separate
locked release binaries as `base` and `head`, the frozen archive as `archive` and the full Mathlib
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
declined prefix (one-based last record, variant and reason). A prefix can end
with a pending let or projection that a later declaration checks. In that case
the probe stops even if the complete stream passes. Rejections, unexpected
exits and timeouts fail the probe. Use this for early stops, not timing.
The CLI does not expose counters, so the probe prints `parsed=unavailable
verified=unavailable`. Never substitute prefix lengths or estimated group
sizes. Report diagnostics separately, including unavailable base counters.
Record all gains, losses, wrong answers and errors. Compare the full Mathlib
stream separately from the [downloadable subset](performance.md#local-arena-replay).
