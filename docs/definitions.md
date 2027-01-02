# Standalone definitions (LEAN-14)

`def` must have exactly the fields `name`, `levelParams`, `type`, `value`,
`all`, `safety` and `hints`. The [common stream rules](soundness.md) apply.
Only `safe` with a singleton group matching the canonical name may proceed.
`partial`, `unsafe` and mutual groups decline. Hints `opaque`, `abbrev` and
`{"regular": <u32>}` grant no typing or reduction privileges. The separate
`opaque` declaration tag still declines. Values can [reference earlier checked
declarations](soundness.md#checked-constant-references-lean-12), never the
current declaration or a later one. [Conversion](conversion.md) can unfold
earlier checked safe definitions, never theorems or the current definition.
Only a fully checked definition publishes a body. There is no recursive definition rule.

## Typing and completion

The simple walk in `src/kernel/definition.rs` checks the declared type first. Starting empty,
check each product domain in the preceding context, then its result in the
extended context. Components are scoped sorts or variables whose lifted types
are sorts; domains may also be checked proposition arrows. This establishes
formation by the product rule without
needing to compute the declared type's own sort. Infer the value separately
from the empty context, sharing only the declaration's universe scope. Compare
every inferred component, result first, against the reversed declared vector.
No proposition restriction applies to a definition. The simple theorem walk
uses `check_prop` and permits only restricted proposition arrows as product values.

To infer a product **as a value**, check each component before extending the
context. `Sort u` has universe `succ u`; a variable of type `Sort u` has
universe `u`. Restore the original context and fold the domain universes
from innermost to outermost into the body's universe with `imax`. Look up
normal forms by scope-local ID; never compare IDs as heights. The existing
normalization limits apply. [Head beta](beta.md) checks computed lambda
annotations in the value but cannot use a product's universe as its body.
Where the format permits, a decline restarts the
whole definition under the [shared inference rules](products.md), including
when the first domain is an application.

The shared name set contains only checked declarations. A duplicate, read
failure, invalid later declaration, malformed or unsupported suffix stops the
stream. There is no success until a clean EOF with a nonempty set.

AC-1: Safe single definitions require scoped, formed types and matching values.
Test: `cargo test --locked --test cli definitions::`

AC-2: Only a fully validated nonempty declaration stream can succeed.
Test: `cargo test --locked --workspace` (`checked_declaration_eof`, `read_error_after_valid`)

## Bounded implementation proofs

`bash scripts/check-proof.sh` includes both production functions:

- `kernel::definition::complete_signature`: for arbitrary `BinderType` vectors
  of lengths 0–5, `compare` succeeds exactly for nonempty equal lengths with
  every declared position equal to its reflected inferred position.
- `level::product_universes`: for 0–4 domain indices and a body index into
  three arbitrary `u32` universe values, `product` instantiated with numerical
  `imax` gives zero for a zero body and the maximum of all levels otherwise.
  This checks the fold assuming pointwise `imax`, not the normal-form join.

These bounds do not restrict the executable. The existing guarded-atom proof
is separate. Decoding, whole normal forms, interning, context construction,
inference, publication and EOF handling remain outside these proofs.

LEAN-78 AC-1: `complete_signature` uses MiniSat for this harness alone. After
Kani setup, three consecutive runs must verify with all three covers, each
within the existing 120-second limit. Test: `bash scripts/test-complete-signature.sh`

## Reproduction

Use Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`) with its
`leanexport` on `PATH`. From the repository root, set `BASE` to the absolute
path of a separately built `a27137ea968c` release binary (or `059fd5c8e953`
for the original baseline). With the default Cargo target directory:

```sh
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
bash scripts/check-proof.sh
python3 scripts/check-definitions.py target/release/leanfish
ARCHIVE=/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz
python3 scripts/check-arena.py "$ARCHIVE" "$BASE" target/release/leanfish
```

The differential compiles `tests/fixtures/Definitions.lean`, exports each
definition independently and expects five accepts. Reversing the declared type
and value of `propAtType` and `sortAtSucc` must fail in Lean and produce
`invalid:` for the corresponding mutated exports. Neither Lean nor the test
runner participates in checker decisions.

Standalone LEAN-14 `cb9adefe` replay before constant integration, against
`a27137ea968c`: valid accepts 0 → 28 of 258,
invalid rejections 8 → 19 of 235 (10 new typing rejections, one new malformed
parameter list). This includes accepting `001_basicDef` and rejecting
`002_badDef` and `129_dup_defs`. Compared with `059fd5c8e953` there are also
three inductive rejections (`047`–`049`) already present on `a27137ea968c`.
Neither comparison lost decisions or produced wrong verdicts, crashes or
timeouts. Of 446 remaining declines, 436 stop at expressions (433 `const`,
three `letE`), six at product domains, two at format, one at an axiom and one
at the universe parameter limit. A later stop is not a completed check.
This is not an official or full-suite report.

AC-3: Require the Lean differential and paired public and full Mathlib operator
reports on the published revisions before review; these remain pending on the
author checkout. Preserve CI and independent review and proof gates.
Test: `python3 scripts/check-definitions.py target/release/leanfish && python3 scripts/check-arena.py "$ARCHIVE" "$BASE" target/release/leanfish`
