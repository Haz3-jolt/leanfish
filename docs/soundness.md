# What a successful run means

**Target, not a proved theorem:** exit 0 implies a completely decoded stream
and a derivation for every declaration, in its actual context, with no imported
axioms. The only machine-checked part so far is the bounded lookup lemma below.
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
   `Arena::get` uses IDs from the same append-only arena. `lam` and `forallE`
   validate the binder's name and one of `default`, `implicit`, `strictImplicit`,
   `instImplicit` before discarding both. `bvar` stores a relative index, not
   a typing judgment. Even unused nodes must decode; open syntax need not be
   closed in isolation. Every use in a declaration is checked anew.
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
- **Propositions.** `check_prop` starts empty. A variable is a proposition
  precisely when lookup gives `Prop`. A product `∀ x : A, B` is a proposition
  when `A` is an admitted domain and `B` is a proposition after adding `A`
  (impredicative product formation). `Prop` itself is not a proposition.
- **Introduction.** Only after formation succeeds, `check_proof` starts empty.
  To check `fun x : A => t` against `∀ x : D, B`, both domains must check in
  the old context and give equal `BinderType`s. Extend by that type and check
  `t` against `B`. Equality is structural on these two domain forms, independent
  of binder names or `ExprId`. Product bodies are compared under the same binder.
- **Variable.** At an expected propositional `#j`, the proof `#i` succeeds
  only if lookup yields exactly `Var(j)` after lifting. No other pair succeeds.

Both traversals follow body edges iteratively. There is no judgment cache,
conversion oracle, reduction or implicit axiom. For example expression 1 in
the fixture denotes `P` in the inner annotation but `h` in the body. The type
of `h` was stored as `Var(0)` and becomes `Var(1)` in the body.

## Machine-checked obligation

On x86-64 Linux with rustup, Rust 1.100.0, Cargo's bin directory on `PATH`,
and network access for installation, run from the root:

```sh
cargo install kani-verifier --version 0.69.0 --locked
kani setup
bash scripts/check-proof.sh
cargo test --locked lookup_lifts_dependent_binder
```

The script checks the Kani version and invokes the standalone verifier on
`src/context.rs` directly. `lookup_selection_and_lift` and the arbitrary
input generator are enabled only under `cfg(kani)`. The harness calls the
same `lookup` body used by the kernel, not a reimplementation. Kani 0.69.0
uses CBMC 6.11.0 here. Check for one successfully verified harness, no failed
checks and four satisfied cover properties. A failed assertion fails the script.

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
The executable does **not** impose the proof's depth bound.

## Limits and trust

The proof assumes valid Rust slices and enum representations and trusts Kani's
Rust translation, its toolchain, CBMC and solver. It is not a proof about
optimized machine code. Context construction, deeper contexts, decoding,
the arena and its IDs, declaration handling, formation, introduction and the
driver are tested, not verified. We rely on the stated rules matching Lean,
Rust and its standard library, Serde/JSON, compilation, OS I/O, hardware and
sufficient memory. No consistency, resource bound or full Lean result follows.

Malformed input and invalid derivations both exit 1 with distinct diagnostics.
Exit 2 declines other format versions, level definitions, universe parameters,
mutual groups, product domains, axioms, definitions, opaque declarations,
quotients, inductives, recursors, applications, constants, lets, projections,
literals and expression metadata. Before declining a recognized 3.2.0 record,
the decoder checks its name, level and expression references against the
tables so far, including nested inductive declarations and recursor rules.
`bad_references` mutates these fields independently. A decline does not imply
that non-reference fields, group semantics or typing were validated. Unknown
record shapes are malformed. There is no support
yet for global dependencies, general universes, substitution, reduction or
definitional equality.

## Next rule: dependent application

Add a checked function type for `f`, require it to be `∀ x : A, B`, check
`a : A` **before** deriving `f a : B[a/x]`. Prove substitution shifts free
indices of the argument under intervening binders and lowers references past
the removed binder. Exercise actual `app` nodes (not pre-reduced proofs):

- Under `P : Prop, p : P`, `(fun (X : Prop) (x : X) => x) P p : P` → exit 0.
- Under distinct `P Q : Prop, q : Q`, use `P q` with the same function → exit 1.
- Under `R : Prop`, `(fun (X : Prop) (Y : Prop) (x : X) => x) R` must check
  against `∀ Y : Prop, R → R` (exit 0), **not** `∀ Y : Prop, Y → Y` (exit 1).
