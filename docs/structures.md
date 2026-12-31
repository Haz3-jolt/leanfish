# One-field structures: test-only integration

**Release authorization is disabled.** P-652 authorized a test-only integration
on the provider refresh `9f7321c` (includes LEAN-11 and LEAN-14 at `f12a9b2b`).
P-1020 retains the hold pending the published pair. The general LEAN-12
constant/substitution changes are not in this checkout. There is no CLI flag,
input metadata or runtime environment setting to authorize a structure.

- AC-1: `cargo test --locked --lib structures::` exercises the typed decoder,
  semantic checks, shared declaration table, rollback and clean EOF.
- AC-2: `bash scripts/check-structures.sh` regenerates the Lean differentials.
  `bash scripts/check-proof.sh` runs all implementation harnesses.
- AC-3: `cargo test --locked --test structures` checks the release boundary.
  The paired executable replay and prefix counters below measure coverage.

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

## Publication and downstream use

The test decoder retains safety, recursion and elimination flags and resolves
constant names and universe arguments into the arena. `check_structure`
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

Lean v4.38.0-rc1 (`4b0b4e96`, lean4export 3.2.0) and Kani 0.69.0 were run
locally. With the pinned `lean` and `leanexport` on `PATH`, the script compiles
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
publish the affected definition. CI runs the fixtures in debug and optimized
tests (`bash scripts/check-structures.sh --fixtures`) without Lean or Git history.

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

P-601 and P-762 measured the **old** `3e86fde1` against `f12a9b2b` and
`e795b0b7` respectively: 42 lost correct decisions (28 valid, 14 invalid),
zero gains, wrong answers or errors. The old `4fb59ee` comparison was stale.
R-127 compared a locked release build before edits at provider HEAD `9f7321c`
(release sources identical to local `origin/main` `f12a9b2b`) with this
working tree. These are local prerequisite results, **not** measurements of
the future published SHA or of the newer operator base.

| cb9adefe, 493 inputs | Valid accepted / 258 | Invalid rejected / 235 | Declines | Gained / lost / wrong / errors |
| --- | ---: | ---: | ---: | ---: |
| Refreshed baseline | 28 | 19 | 446 | — |
| Edited release | 28 | 19 | 446 | 0 / 0 / 0 / 0 |
| Test-only integration vs edited release | 29 | 38 | 426 | 20 / 0 / 0 / 0 |

All release exit codes and diagnostics matched. Test-only gains include one
valid structure and 19 rejections by existing group validation now reachable
past constants. They are **not** additional release decisions.

`frozen_progress` counts successfully parsed typed lines (including a parsed
line that stops checking) separately from entries actually published. A
group contributes three declarations, not one. Each input starts empty.

| Mode | Parsed lines | Verified declarations | Of which structure members | First unsupported record tags |
| --- | ---: | ---: | ---: | --- |
| Default | 7,130 | 58 | 0 | 433 const, 3 letE, 6 def, 1 thm, 2 meta, 1 axiom |
| Test-only | 21,124 | 70 | 12 | 398 inductive, 14 def, 5 thm, 3 letE, 2 meta, 2 axiom, 1 natVal, 1 proj |

First unsupported positions range from 1 to 607 in both modes. The default
436 expression stops are 433 `const` (221 valid, 212 invalid) and three
`letE` (all valid). To reproduce, supply the two release executables and the
frozen archive. The diagnostic prints each first unsupported record and tag.

```sh
python3 scripts/check-arena.py "$archive" "$base" "$head"
mkdir -p target/frozen
tar xzf "$archive" -C target/frozen
find target/frozen -name '*.ndjson' -type f | cargo test --locked --lib structures::frozen_progress -- --ignored --exact --nocapture
```

**Full Mathlib was not mounted.** On the separately generated Lean export
`zero-add-eq.ndjson`, default mode parses 12 lines, verifies zero declarations
and declines the first `const`. Test-only mode verifies three members at
record 43 (Zero), six at 81 (Add), then declines indexed Eq at 122 (122 parsed,
121 completed). This is not a full Mathlib result. On publication the operator
must repeat the paired release runs on the exact refreshed base and snapshot,
including full Mathlib, and run `bash scripts/check-structures.sh --frontier "$mathlib"`
to assert both prefix measurements. Nine other large valid inputs remain
unmeasured. Keep authorization off pending shared LEAN-12 integration, fresh
operator results, independent review and CI.
