# What a successful run means

**Target, not a proved theorem:** exit 0 implies a completely decoded stream
and a derivation for every declaration, in its actual context, with no imported
axioms. Only the bounded lookup, application and prefix-step lemmas below are machine-checked.
The rest of this document describes the implementation and its test obligations.

## From bytes to declarations

The input profile is a subset of the Lean Language Reference, §28.1, *Lean
Export Format*, NDJSON 3.2.0. The [fixture](../tests/fixtures/README.md) pins
the exporter. Its distribution includes `LeanExport/Basic.lean`,
`LeanExport/Scan/Writer.lean` and `LeanExport/Parse.lean` under `src/lean`.

1. `src/main.rs` passes locked stdin to `check_export` (`src/lib.rs`).
   `Decoder::next_record` (`src/export.rs`) reads one UTF-8 line at a time.
   It accepts a complete final JSON object without a trailing newline. Only a
   zero-byte read yields `None`; blank lines, broken JSON, extra values and
   read errors are malformed. `incremental_shared_decode` withholds the next
   line and even EOF; `read_error_after_valid` injects an error after a proof.
2. `Line` and `Object` require the supported object shapes, not positional
   arrays, with no duplicate, missing or extra fields. The first and only
   `meta` header must contain `format.version` equal to `3.2.0`, string
   `lean.version`, `lean.githash`, `exporter.name` and `exporter.version`.
   The provenance strings are not evidence for acceptance.
3. Table indices and de Bruijn indices must fit `u32` (losslessly convertible
   to `usize` on supported 32/64-bit targets). Names start with anonymous 0.
   `str` and `num` (numeric component up to `u64::MAX`) extend an earlier name.
   `Decoder::add_name` interns the pair of canonical prefix and tagged component,
   so different wire indices cannot hide a duplicate declaration. `LevelId`
   has just one inhabitant, predefined zero. Only `sort` at zero gives `Prop`.
4. `Arena::push` (`src/term.rs`) assigns dense `ExprId`s from 0. `resolve`
   checks every child before insertion. Thus edges go strictly backward and
   `Arena::get` uses IDs from the same append-only arena. An `app` object
   requires exactly `fn` and `arg`, both earlier expression IDs. `lam` and `forallE`
   validate the binder's name and one of `default`, `implicit`, `strictImplicit`,
   `instImplicit` before discarding both. `bvar` stores a relative index, not
   a typing judgment. Even unused nodes must decode; open syntax need not be
   closed in isolation. A domain check can be reused only in the identical
   validated prefix described below.
5. For `thm`, the name is non-anonymous, `type` and `value` already exist,
   `levelParams` is empty and `all` contains exactly the theorem's own name.
   `check_export` tracks canonical declaration names and rejects repeats.
   It calls `check_theorem` on every theorem before proceeding. Metadata,
   names and expressions never count as declarations. Success requires clean
   EOF and a nonempty declaration set. Any error propagates immediately;
   there is no second route to exit 0. Tests include multiple theorems, an
   invalid second proof, a shared variable escaping its scope and truncated
   or unsupported suffixes, also run against the release binary.

## Typing rules in `src/kernel.rs`

Contexts list binder types oldest first; `#0` is the newest variable. A
stored type is relative to the context **before** its binder. The context is
well formed if each entry is `Prop` or `Var(j)` referring in that prefix to
a variable of type `Prop`. The empty context is well formed.

- **Domains.** `check_domain` admits `Prop` as a type (assuming the usual
  `Sort 0 : Sort 1` rule), or `#j` when `check_prop_var` finds `Prop` by
  lookup. Neither a proof variable nor a lambda is a type here.
- **Propositions.** In `check_prop`, a variable is a proposition
  precisely when lookup gives `Prop`. A product `∀ x : A, B` is a proposition
  when `A` is an admitted domain and `B` is a proposition after adding `A`
  (impredicative product formation). `Prop` itself is not a proposition.
- **Variable.** `infer` starts in the shared context after formation succeeds.
  The type of `#i` is exactly the result of lifted lookup; absence is invalid.
- **Introduction.** For `fun x : A => t`, check `A` in the old context,
  extend by `A` and infer `t : B`. Restore the old context and return
  `∀ x : A, B`. Both inferred and declared types are vectors in reverse
  order: `[result, innermost domain, …, outermost domain]`. Each component
  is relative to the binders outside it. A singleton has no function domain.
- **Application.** Infer `f : ∀ x : A, B` and `a : A` in the same context.
  `apply` in `src/context.rs` requires a nonempty codomain and compares the
  entire argument type with `[A]` before substituting. Return `B[a/x]` by
  truncating the updated vector to the length returned on success. For a
  `Prop` domain the argument must be a proposition variable `#k`. For a
  `Var(j)` domain it can be a proof expression: no type in this fragment
  can mention that proof, but removing the binder still changes indices.

At depth `d` under the removed binder (zero at the next domain), `Prop`
and indices below `d` are unchanged. Indices above `d` decrease by one.
An index equal to `d` denotes the removed variable: replace it with `k + d`
to avoid capture. Fail if this needs a missing variable, a proof as a type,
or an overflowing index. A failed substitution discards the whole inference.

`check_theorem` requires structural equality of the two complete vectors,
independent of names or `ExprId`. Both traversals are iterative; `infer`
uses frames to return from lambda bodies and to visit both operands of an
application in order. There is no proof or declaration verdict cache,
conversion oracle, reduction or implicit axiom. For example expression 1 in
the fixture denotes `P` in the inner annotation but `h` in the body. The type
of `h` was stored as `Var(0)` and becomes `Var(1)` in the body.

### Paired binders (LEAN-5)

The two walks would start empty. While the next product and lambda have
the same domain ID, `check_theorem` uses one domain validation for both
before extending their common context. Inductively, both walks would see the same
arena node in exactly this context and push the same entry. A failure here
is the type walk's own error. No proof-only check moves ahead of formation.

At the first mismatch or other shape, `check_prop` checks the entire remaining
type, returning only the reversed suffix and restoring the shared context.
`infer` checks the remaining proof there, including any applications. The
full vectors would append the same reversed prefix to both results, so
comparing the residual vectors is equivalent. Different IDs can still give
equal types. No mutable residual context survives the theorem.

`paired_binders_match_separate_walks` compares exact results against starting
both walks separately on 4,096 combinations of domains and tails, including
distinct IDs for `#0`, scope errors, applications and unsupported products.
This is a differential test, not a formal proof of the traversal.

AC-1: Check shared domains once and preserve formation, inference, diagnostics
and stream validation. Test: `cargo test --locked --workspace`

### Validated prefix chain (LEAN-6)

`check_export` owns one `PrefixCache`. Arena entries never change and the
fragment has no global dependencies. Each theorem starts at prefix ID 0.
The cache holds **one append-only chain**, not a table of judgments keyed
by expression ID or depth alone. ID `p` denotes exactly `rows[..p]` in
this chain. Only the paired walk advances an ID, one checked step at a time.

The direct slot for `(p, domain)` is `p`, so all domains of a given parent
collide. `PrefixKey::matches` checks the exact entry there: `Prop` represents
only sort zero, and `Var(j)` only the domain `#j`, not an arbitrary variable
of the same type. The decoder excludes universe parameters and other levels.
Binder names and `binderInfo` discarded by the decoder do not affect typing.
Use in the remaining type or proof is **not** predicted by this key: both
tails are always checked. An extension to the language that changes these
dependencies must revisit the key.

Inductively, at the end of the chain only a successful `check_domain` can
publish the next entry. At an occupied slot an exact match therefore yields
the same entry that fresh checking would push. No slot is replaced. On a
collision, ineligible shape or full chain, `check_theorem` copies only the
matched prefix and checks this and all subsequent domains normally, never
resuming reuse at a coincidentally equal depth. Otherwise it copies the
prefix once at the end of the paired walk. The local context can then change
without affecting any cached fact. A later error still fails the export.

The cache reserves 1,024 `BinderType` entries and never grows (16,384 row
bytes on the tested x86-64 target, plus the vector header and limit). This
does not bound ordinary checking memory. `prefix_cache_statistics` exercises
the test-only counters. For a separate unscored run on a valid export:

```sh
LEANFISH_DIAGNOSTIC_INPUT=tests/fixtures/identity.ndjson \
  cargo test --locked --lib prefix_cache_diagnostics -- --ignored --nocapture
```

This reports disabled then enabled checks. Each attempted step counts once;
misses include failed validation and fallback. A fallback counts the switch
to local checking, not subsequent binders. Peak bytes include the test struct
and reserved rows, not allocator overhead or the local context. Neither
diagnostics nor a cache toggle are available to the release CLI.

## Machine-checked obligations

On x86-64 Linux with rustup, Rust 1.100.0, Cargo's bin directory on `PATH`,
and network access for installation, run from the root:

```sh
cargo install kani-verifier --version 0.69.0 --locked
kani setup
bash scripts/check-proof.sh
cargo test --locked lookup_lifts_dependent_binder
```

The script checks the Kani version and runs two standalone harnesses on
`src/context.rs` and one library harness via `cargo kani` (4 GiB virtual
memory per process, GNU `timeout` at 120 s per harness). Only the harnesses
and arbitrary input generator need `cfg(kani)`; they call the production
`lookup`, `apply`, `PrefixCache::step` and `check_domain` bodies. Kani 0.69.0 uses CBMC
6.11.0 here. Check for zero failed checks and four satisfied cover properties
**per harness**. A failed assertion fails the script.

### `lookup_selection_and_lift`

For **every** prefix length `0 ≤ n ≤ 8` of eight symbolic `BinderType`s and
every 64-bit `usize` index `i`, with unrestricted `usize` payloads:

- If `i ≥ n`, the result is `None`, including when `i + 1` would overflow.
- Otherwise select entry `n - 1 - i`. For `Prop` return `Some(Prop)`.
  For `Var(j)` return `Some(Var(j + i + 1))` if representable, else `None`.

The specification subtracts in a different order from the implementation
and computes the expected sum in `u128`, then converts back. The sole input
restriction is the array bound: this includes all well-formed contexts of
these lengths and also malformed entries. The covers witness the maximum
index, `Prop`, overflow and a nontrivial successful lift at depth eight.
Removing the lift failed both the symbolic assertion and the concrete
regression (stored `Var(0)` instead of `Var(1)` immediately after introduction).

### `application_and_substitution`

For all function type lengths `0..=5`, argument type lengths `0..=2` and
optional variable indices, including arbitrary `BinderType` entries and
all 64-bit payloads, `apply` returns `None` for a missing domain or codomain,
a non-singleton or mismatched argument type, or a substitution failure as
defined above. Otherwise it returns the old length minus one, and every
component of that prefix equals the specified substitution. The harness
checks positions from the result outward, computing depth from position
and checking the lifted sum in `u128`. It uses unwind bound 6. Covers
witness mismatch, overflow, simultaneous lifting under at least two binders
with lowering and preservation, and lowering for a non-variable proof.
### `prefix_reuse_matches_validation`

For arbitrary rows of length `1..=8`, any occupied parent slot `p` and two
independently chosen `Prop` or `BVar(usize)` domains, check the production
step first on `rows[..p]` with space to append. Failed validation must return
an error; success must request appending exactly the fresh entry. With this
entry in slot `p` and arbitrary later rows, the second step must return a hit
if and only if fresh validation under `rows[..p]` gives that same entry.
Otherwise it must request fallback. Unwind bound 9; covers witness failed
insertion, fallback, a `Prop` hit and a `#6` hit at parent 7.

This is a single-step result. It assumes the caller selects the correct
parent and publishes the returned entry. Vector mutation, copying, capacity
fallback, traversal and export isolation are tested, not machine-proved.
None of the harness length bounds restrict input to the executable.

## Limits and trust

The proof assumes valid Rust slices and enum representations and trusts Kani's
Rust translation, its toolchain, CBMC and solver. It is not a proof about
optimized machine code. The application lemma assumes supplied type vectors
and a supplied variable index; it does not establish that inference computes
these correctly. Larger lengths, context construction, decoding, arena IDs,
declaration handling, formation, inference frames, vector truncation and the
final comparison are not verified. We rely on the stated rules matching Lean,
Rust and its standard library, Serde/JSON, compilation, OS I/O, hardware and
sufficient memory. No consistency, resource bound or full Lean result follows.

Malformed input and invalid derivations both exit 1 with distinct diagnostics.
Exit 2 declines other format versions, level definitions, universe parameters,
mutual groups, product domains, axioms, definitions, opaque declarations,
quotients, inductives, recursors, applications in types, products as terms,
computed propositions as `Prop` arguments, constants, lets, projections,
literals and expression metadata. Before declining a recognized 3.2.0 record,
the decoder checks its name, level and expression references against the
tables so far, including nested inductive declarations and recursor rules.
`bad_references` mutates these fields independently. A decline does not imply
that non-reference fields, group semantics or typing were validated. Unknown
record shapes are malformed. There is no support
yet for global dependencies, general universes, general substitution, reduction or
definitional equality.

## Release stdin: dependent application

Run from the repository root. The test constructs NDJSON with actual `app`
nodes, not pre-reduced proofs, and checks the exit codes and diagnostics:

```sh
cargo build --release --locked
LEANFISH_TEST_BIN="${CARGO_TARGET_DIR:-target}/release/leanfish" \
  cargo test --locked --test cli dependent_application -- --exact
```

- Under `P : Prop, p : P`, `(fun (X : Prop) (x : X) => x) P p : P` → exit 0.
- Under distinct `P Q : Prop, q : Q`, apply the same function to `P` then `q`
  with expected result `P` → exit 1 (argument mismatch).
- Under `R : Prop`, `(fun (X : Prop) (Y : Prop) (x : X) => x) R` must check
  against `∀ Y : Prop, R → R` (exit 0), **not** `∀ Y : Prop, Y → Y` (exit 1).

AC-1: Accept identity application and correctly shifted nested binders;
reject a mismatched argument and a captured codomain. Test: `dependent_application` in `tests/cli.rs`
