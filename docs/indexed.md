# Indexed reflexivity in the release checker

- AC-1: Validate a renamed family, constructor, recursor and computation before use in the 3.2.0 stream. Test: `bash scripts/check-release.sh target/release/leanfish`
- AC-2: Compare positive and forged inputs with pinned Lean, exercise atomic registration and check the bounded implementation lemmas. Test: `bash scripts/check-indexed.sh && cargo test --locked --lib indexed_registration_is_atomic && bash scripts/test-kani-setup.sh`
- AC-3: Replay a fresh minimal export and compare both locked binaries on all 493 frozen inputs, failing on wrong verdicts or lost decisions. Test: `bash scripts/check-indexed.sh && python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`

## Judgment

After [structural checking](inductives.md), `src/export/indexed.rs` accepts
only one safe, nonrecursive, nonnested family, one constructor and its recursor.
The names below are metavariables. All parameters and arguments are explicit:

```text
F.{u} : (A : Sort u) → A → A → Prop
c.{u} : (A : Sort u) → (a : A) → F A a a
R.{v,u} : (A : Sort u) → (a : A) →
          (M : (b : A) → F A a b → Sort v) →
          (s : M a (c A a)) → (b : A) → (h : F A a b) → M b h
rule for c : fun A a M s => s
```

`src/indexed.rs` projects only requested nodes of the same decoded arena.
Zero and canonical parameter names are distinct; compound levels are outside
this schema. `Candidate::derive` checks the two uniform parameters and one
index, including the repeated point in the constructor result. Lean compares
constructor parameter domains by conversion. For `Sort u` and `A`, the checker
rejects rigid mismatches but declines applications and constants that may
require reduction. Generated recursor and rule annotations remain syntactic.

A fieldless singleton in Prop has no recursive occurrences or hidden data. Require both
K flags and large elimination, with no impredicativity flag, projections or
eta. A Prop-only recursor without rules is outside the fragment, not evidence
of invalidity. A constructor with an extra data field `secret : A` cannot
acquire K or large elimination by changing flags.

`Schema::check_rec` requires a fresh leading target universe, reconstructs
the dependent motive, minor, major and conclusion at their respective binder
depths, and checks the four lambda annotations and body of the sole rule.
The constructor substitutes `a` for the index and `c A a` for the major,
so the conclusion specializes to the type of `s`. Only then does the validator
return the same `CheckedGroup` as the [structure validator](structures.md),
with a distinct `Recursor::Indexed` descriptor. `CheckedGroup::publish`
preflights all three names before extending the single signature map. A failed
rule or collision on the last member leaves the preceding environment intact.

For a safe definition with fresh parameters `u,v`, the separate computation
judgment requires the first four binders above in both type and value, the
result `M a (c A a)` under the seed binder, and the body
`R.{v,u} A a M s a (c.{u} A a)`. It looks up the checked recursor descriptor
and checks each argument, including the supplied index independently of the
witness. `Eliminator::compute` returns the seed expression. This is not general
application, reduction on neutral proofs, recursive indices or conversion.
There is no extension to the 3.1.0 profile.

## Evidence and limits

`src/indexed/proof.rs` invokes the production schema with unwind bound 8 on
three fixed acyclic tables. Other than the symbolic operands listed here,
names, topology, domains and universe parameters are fixed:

- `indexed_constructor`: optional hidden field, arbitrary `u32` field count,
  constructor index variable and level, and all eight flags. Success requires
  the exact fieldless shape and permissions.
- `indexed_elimination`: given the schema, vary the major and result index
  variables and the rule-body variable over all `u32` values.
- `indexed_computation`: given the descriptor, vary the call index and
  constructor point variables independently. Only the correct pair returns
  the seed ID.

These are not proofs of decoding, projection, environment mutation, arbitrary
term graphs, unbounded substitution, Lean consistency or end-to-end soundness.
The stdin and atomicity tests exercise individual integration cases, not
those general claims.

Build with `cargo build --release --locked` on x86-64 Linux, Rust 1.100.0.
`scripts/check-indexed.sh` uses Lean 4.38.0-rc1
(`4b0b4e960f459d46bcc702df65fcda065cba602f`, export 3.2.0). It regenerates
`tests/fixtures/indexed.ndjson` from `Indexed.lean` and compares bytes.
`leanchecker --from-export` and the release binary separately accept the
60-record `TraceAt` export, the 60-record prelude equality export and both
renamed computations. Both reject a wrong index, forged rule, wrong constructor
result, wrong constructor carrier or point domain, and unauthorized large
elimination. Lean accepts beta-equivalent identity applications in either
constructor domain; leanfish declines both. Lean accepts `SmallAt` from
`WeakIndexed.lean`, the extra-field `HiddenAt` and a witness at the
beta-equivalent point `(fun x => x) a`; leanfish declines all three.
`BadIndexed.lean` also exercises Lean kernel declarations and term diagnostics.
Only tests invoke Lean.

Local `cb9adefe` replay with `ARCHIVE` set to the frozen
`lean-arena-tests.tar.gz`, `BASE` the locked release executable at
`dfda29fef86cda9d0dbb0bf8c4755e3fc09623de` and `HEAD` the R-786 constructor
domain fix on `52e7f9f21daf807f928d5ce3014fe0176b532700`:

| Binary | Valid accepted / 258 | Invalid rejected / 235 | Declined | Wrong | Errors |
| --- | ---: | ---: | ---: | ---: | ---: |
| Base | 33 | 44 | 416 | 0 | 0 |
| Head | 35 | 45 | 413 | 0 | 0 |

Two valid accepts and one invalid rejection gained, none lost. The constructor
domain fix changed no verdicts relative to `52e7f9f2` on these inputs.
The mixed Zero/Add/Eq fixture now checks all
nine signatures through record 122. Both minimal 60-record exports changed
from `unsupported: structure shape`
(exit 2) to silent exit 0 on the same binaries with cleared environments.

Separately, the [diagnostic replay](structures.md#independent-operator-replay)
counts 372 first stops at `inductive`, 18 `def`, 14 `quot`, 3 `letE`,
2 each `axiom`, `const`, `proj` and `thm`, and 1 `natVal`. Of the inductive
stops, 240 decline group size, including many two-constructor recursive
families. These counts are not release verdicts or a Mathlib measurement.
Independent paired replay and full Mathlib are still required on publication.
Full Mathlib, its resource metrics and nine other large valid inputs were not
measured here. Hosted CI, review, integration and release gates remain open.
