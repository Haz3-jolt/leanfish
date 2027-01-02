# Standalone definitions

`def` must have exactly the fields `name`, `levelParams`, `type`, `value`,
`all`, `safety` and `hints`. The [common stream rules](soundness.md) apply.
Only `safe` with a singleton group matching the canonical name may proceed.
`partial`, `unsafe` and mutual groups decline. Hints `opaque`, `abbrev` and
`{"regular": <u32>}` grant no typing or reduction privileges. The separate
`opaque` declaration tag still declines. In 3.2.0, values can [reference earlier checked
declarations](soundness.md#checked-constant-references), never the
current declaration or a later one. [Conversion](conversion.md) can unfold
earlier checked safe definitions, never theorems or the current definition.
Only a fully checked definition publishes a body. There is no recursive definition rule.

## Typing and completion

The [simple walk](../src/kernel/definition.rs) first checks for an exact
[enumeration recursor forwarding](enumerations.md#downstream-use). Otherwise
it checks the declared type before inferring the value. Starting empty,
check each product domain in the preceding context, then its result in the
extended context. Components are scoped sorts or variables whose lifted types
are sorts; domains may also be checked proposition arrows. This establishes
formation by the product rule without
needing to compute the declared type's own sort. Infer the value separately
from the empty context with the same universe scope and work budget. Compare
every inferred component, result first, against the reversed declared vector.
No proposition restriction applies to a definition. The simple theorem walk
uses `check_prop` and permits only restricted proposition arrows as product values.

To infer a product **as a value**, check each component before extending the
context. `Sort u` has universe `succ u`; a variable of type `Sort u` has
universe `u`. Restore the original context and fold the domain universes
from innermost to outermost into the body's universe with `imax`. Look up
normal forms by scope-local ID; never compare IDs as heights. The existing
normalization limits apply. [Head beta reduction](beta.md) can compute a
lambda annotation in the value, but knowing a product's universe doesn't
give the checker a body to substitute. Where the format permits, a decline
restarts the whole definition under the [shared inference rules](products.md),
including when the first domain is an application.

The shared name set contains only checked declarations. A duplicate, read
failure, invalid later declaration, malformed or unsupported suffix stops the
stream. There is no success until a clean EOF with a nonempty set.

Run `cargo test --locked --test cli definitions::` for signature checks.
The workspace tests `checked_declaration_eof` and `read_error_after_valid`
cover the stream boundary.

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

Of these two harnesses, only [`complete_signature`](../src/kernel/definition.rs)
selects MiniSat explicitly. Its three cover goals show that both outcomes are
reachable. The accepting case matches five entries with a variable as the
result. In both rejecting cases the results match, but either the single
domain types differ or only one signature has a domain.

After [setting up Kani](../CONTRIBUTING.md#choose-additional-checks), run
`bash scripts/test-complete-signature.sh`. The
[regression check](../scripts/test-complete-signature.sh) requires three
consecutive runs to verify the assertion and reach all three cover goals,
each run within 120 seconds.

## Reproduction

With Python 3 and the [pinned Lean distribution](../tests/fixtures/README.md)
on `PATH`, run from the repository root:

```sh
cargo build --release --locked
bash scripts/check-release.sh target/release/leanfish
python3 scripts/check-definitions.py target/release/leanfish
```

The differential compiles `tests/fixtures/Definitions.lean`, exports each
definition independently and expects five accepts. Reversing the declared type
and value of `propAtType` and `sortAtSucc` must fail in Lean and produce
`invalid:` for the corresponding mutated exports. Neither Lean nor the test
runner participates in checker decisions.

Earlier replays that stopped at every `const` predate checked constant
references. Compare [whole-stream verdicts](performance.md#local-arena-replay)
on the revisions under study rather than carrying those counts forward.
