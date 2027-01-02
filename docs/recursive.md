# Direct recursion in 3.2.0 exports

The [shared validator](inductives.md) checks recursive fields, including
supported occurrences under function binders, alongside other fields.
It derives induction hypotheses in field order. `CheckedGroup::publish`
preflights canonical names before extending the same signature map used by
theorems and definitions. No provisional signature or rule body is published.
The [shared converter](conversion.md) uses the validated rule for a constructor
major, passing its fields but not repeating its parameters. The full
`Recursive.lean` fixture, including `tallyFold` and `strandFold`, checks in
the release binary (`recursive::direct_families_and_renamings`).

For constructor parameters, production checks each domain is a type and
compares it by conversion with the corresponding family domain under the
preceding parameters. Generated recursor and rule annotations still require
the exact schema. `bash scripts/check-conversion.sh` compares all three
positions with pinned Lean using a let equivalent to `Type u`, and tests
a mismatched universe.

## Check the release path

`cargo test --locked --test cli recursive` covers supported shapes,
renamings and adversarial variants. `cargo test --locked
recursive_publication_is_atomic` checks rollback, including a collision
with the recursor via a canonical name alias.

[`check-recursive.sh`](../scripts/check-recursive.sh) is a historical
before/after differential. It specifically expects a base that declines
`Tally` and a candidate that accepts it, not two current binaries. It uses
Python 3, `jq`, the [pinned Lean distribution](../tests/fixtures/README.md)
and the [public archive](performance.md#local-arena-replay). The script
also compares forged operands, rules and negative or nonuniform fields.
The Rust binary itself reads only stdin.

## Standalone probe

`examples/recursive` is a bounded stdin probe, **not** the Arena checker.
No `src/` code calls it. Success means the input fits the checked schema,
not that a theorem was proved. It does not install constants, perform
reduction, or supply a second declaration environment. The driver retains
only a duplicate-name set and the latest checked family for its folds.
It uses the direct field classifier and eliminator templates under
`src/export/recursive/`. The release checker instead uses the shared
[formation](../src/export/inductive/formation.rs) and
[schema](../src/export/inductive/schema.rs) checks.

## Probe schema

Both paths use consecutive tables and backward expression edges. The probe
requires unique names and levels; production compares canonical names and
checks the actual level constructors. Binder names and implicitness are checked for valid syntax
but ignored when comparing terms. No input metadata chooses a reduction.

* One safe family in `Type` or `Type u`, with zero to two type parameters
  in that same universe. Infer their count from the telescope. Check each
  constructor's parameter prefix and require the exact family applied to
  those variables in order as its result. A field is a type parameter's
  element or the fully applied family. The latter may occur
  under up to four function binders whose domains are type parameters.
  Require at least one recursive field.
  Decline indexed, nested and mutual groups and higher-order folds.
* Derive `motive : F params → Sort v` for fresh `v`. Each minor binds its
  constructor fields, then one induction hypothesis per recursive field in order,
  and returns the motive at the fully applied constructor. The final major
  premise returns the motive at that premise. For each rule derive lambdas
  over parameters, motive, minors and fields, selecting the corresponding
  minor applied to all fields and the same recursor called on each recursive
  field (pointwise under lambdas for probe function fields). Compare the
  full syntax with bound variables converted from slots
  to de Bruijn indices. Never evaluate a supplied RHS.
* **Probe only:** a fold is a canonical safe definition immediately following its family
  (apart from table entries). It abstracts a result type, one algebra per
  constructor and the major premise. Reconstruct both signature and lambda
  body using a constant motive and replacing recursive inputs to the algebra
  with induction results. This is an exact template check, not conversion or
  a verdict on arbitrary definitions. Exit 1 reports malformed input or a
  schema mismatch; exit 2 reports an unsupported shape or bound.
* Limit constructors to 2–8 and fields to 0–8 per constructor. Only the probe
  limits stdin to 1 MiB. Direct classification walks at most two applications.
  Recursive comparisons follow
  only the bounded **derived** syntax, never unfolding an untrusted DAG.

## Function fields in the probe

`examples/recursive/occurrence.rs` consumes a checked family shape and the
number of preceding fields. `parameters` records a type parameter as `None`
and a unary type family `B : A → Type u` as `Some(slot_of_A)`. The group
checker supplies only type parameters. The isolated classifier also handles
`B x` for an earlier local `x : A`, and up to two indices (scoped variables
or a variable applied to one variable). It assumes the parameter telescope
and **does not check index types** or authorize an indexed declaration.

Follow only Π codomains. Scan both children of applications and products in
domains and indices for the owner, even under a second negative position:
`(F A → A) → A` fails. Require exact universes, full arity and unchanged
parameter variables at the new depth. A family-free neutral result gives
no witness. Unknown constants, normalization, unproved domains, nested
fields and bounds decline; the scan has 64 node reads per field, 16 pending
siblings, at most four arguments and eight preceding fields.

For `f : Π xs, F params (indices xs)` derive
`Π xs, motive (indices xs) (f xs)`. Parameter slots stay fixed; previous
fields are located relative to `f`, and local slots start **after** all
fields and earlier hypotheses. For nonindexed groups the rule instead
abstracts those locals over `rec params motive minors (f xs)`. Supplied
minor types, rule annotations and RHSs must match exactly. General indexed
typing, shared function-rule validation, checked constants
and function-field registration are separate prerequisites. The probe keys
witnesses by constructor name and field offset. Only groups with witnesses
use `function_eliminator`; direct-only groups use the direct derivation.
Production never uses this standalone occurrence result to register a family.

## Implementation proof boundary

`bash scripts/check-proof.sh` with Kani 0.69.0 checks the actual functions in
`src/export/recursive/field.rs` used by the probe, not the shared validator.
`only_uniform_direct_fields` compares `classify`
to explicit zero-, one- and two-parameter forms over a symbolic five-node
head table (out-of-range edges are `Other`), with up to eight prior fields.
`recursive_calls_in_field_order` checks `fold_recursive` and `de_bruijn` for
all field masks through length eight and prefix lengths 0–11. The selected
indices are strictly decreasing and correspond exactly to recursive fields.
`export::recursive::direct_call_operand` checks the production matcher for an
expected variable against a symbolic index or nullary constant, symbolic slot
and depth 0–19 (11 prefix binders plus eight fields). The three harnesses have
six covers altogether. This assumes correct
classification of family heads and universe arguments by the adapter. It
does not prove parsing, generation of whole minor/rule/fold terms, the
substitution or reduction theorem, or end-to-end soundness.

`examples/recursive/proofs.rs` runs two additional bounded implementation
checks. `strictly_positive_function_fields` compares the actual walk with
an independent case split for one Π, one parameter, 0–8 prior fields and
one index. The parameter index, level match and presence of family
applications in the domain and index vary symbolically. Four covers reach
success, negative, recursive index and captured parameter. The proof starts
at the `View` adapter, not JSON or level comparison.
`occurrence::higher_order_ih_preserves_bindings` checks the complete boxed
term from a scoped witness for `x : A, y : B x`, two indices (local and
previous field), 1–7 prior fields, 0–7 preceding minors and up to one IH
per prior field. It checks both arguments in order and covers two fields
and one earlier IH. It excludes term destruction, classifier-to-witness
composition and general typing. The Sprout differential exercises that
composition against independently constructed syntax and Lean's actual IH.

## Reproduce the probe

Put `lean`, `leanchecker` and `leanexport` from the
[pinned toolchain](../tests/fixtures/README.md) on `PATH`. Set `ARCHIVE`
to the absolute path of the [frozen archive](performance.md#local-arena-replay).

```bash
bash scripts/check-recursive-occurrence.sh "$ARCHIVE"
```

The archive is required. Omit the argument only if the archive is already
at the script's default path. Additional binary arguments after `"$ARCHIVE"`
are for historical controls expected to decline the three families, not
additional builds of the current checker.

The script regenerates `Branch.ndjson`, `Sprout.ndjson` and `Grove.ndjson`,
checks the negative Lean source and runs the focused Rust tests and release
binaries.
Lean rejects the negative declaration, so its stdin case is **synthetic**:
replace `A → Branch A` with `Branch A → A` in the constructor only.

With the frozen `cb9adefe` archive, the script illustrates three boundaries:

- Lean and the release checker accept `Branch`, `Grove` and `Sprout`.
  The probe recognizes the first two as prerequisites and declines `Sprout`.
  Both the probe and the release checker reject the negative mutation.
- The release checker accepts tutorial 044. On 116 and 117 it reports
  malformed recursor counts. Lean rejects these for occurrence errors;
  the Rust verdicts aren't evidence of detecting those errors.
- Lean and the release checker accept 118–122. In 118 and 119 a
  [selector](inductives.md#lean-differential) exposes the recursive target.
  This doesn't enable general nested inductives. The archive lacks
  `corner-cases/positivity-whnf`.

Historical comparisons of direct recursion and the separate function-field
probe are preserved at `eef75463ee4932f5950d07bb4b23786732f87c82:docs/recursive.md`.
For release comparisons, use [unmodified inputs](performance.md#comparing-revisions),
not the example binary or a probe's exit status.

### Reproduce the fold examples

Use Rust 1.100.0 and the [fixture toolchain](../tests/fixtures/README.md)
(Lean 4.38.0-rc1 with bundled `leanexport`). The checked-in NDJSON is exporter
stdout. The Lean source also checks the four fold equations by `rfl`.
Set `ARCHIVE` to the [frozen archive](performance.md#local-arena-replay).

```bash
set -euo pipefail
mkdir -p target
lean -R tests/fixtures -o target/Recursive.olean tests/fixtures/Recursive.lean
LEAN_PATH=target leanexport Recursive -- tallyFold strandFold Canopy >target/recursive.ndjson
cmp tests/fixtures/recursive.ndjson target/recursive.ndjson
cargo build --release --locked --example recursive
probe="${CARGO_TARGET_DIR:-target}/release/examples/recursive"
"$probe" <target/recursive.ndjson
LEAN_PATH=target leanexport Recursive -- Nat List | "$probe"
LEANFISH_RECURSIVE_BIN="$probe" cargo test --locked --test recursive
tar -xOf "$ARCHIVE" bad/tutorial/054_indNeg.ndjson >target/negative.ndjson
status=0
"$probe" <target/negative.ndjson 2>target/negative.log || status=$?
test "$status" = 1
grep -Fx 'invalid: negative recursive occurrence' target/negative.log
```

The probe matches the groups and fold bodies. The negative case fails
on the constructor before reaching its inconsistent recursor. Neither
result adds any checked declarations to the production environment.
