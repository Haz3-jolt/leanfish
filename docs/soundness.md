# What a successful run means

**Target, not a proved theorem:** exit 0 implies a completely decoded stream
and a derivation for every declaration, in its actual context, with no imported
axioms. Only the bounded lookup, application, parameter pairing and level
lemmas below are machine-checked.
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
   so different wire indices cannot hide a duplicate declaration or parameter.
   `Levels` starts with implicit zero. Consecutive `il` records from 1 add
   `param` (a non-anonymous name), `succ`, `max` or `imax` with strictly
   earlier level operands. `sort` and every entry of `const.us` must reference
   existing levels. Only a sort at a level equal to zero gives `Prop`.
4. `Arena::push` (`src/term.rs`) assigns dense `ExprId`s from 0. `resolve`
   checks every child before insertion. Thus edges go strictly backward and
   `Arena::get` uses IDs from the same append-only arena. An `app` object
   requires exactly `fn` and `arg`, both earlier expression IDs. `lam` and `forallE`
   validate the binder's name and one of `default`, `implicit`, `strictImplicit`,
   `instImplicit` before discarding both. `bvar` stores a relative index, not
   a typing judgment. Even unused nodes must decode; open syntax need not be
   closed in isolation. Every use in a declaration is checked anew.
5. For `thm`, the name is non-anonymous, `type` and `value` already exist,
   `levelParams` lists distinct non-anonymous names and `all` contains
   exactly the theorem's own name.
   `check_export` rejects repeated canonical declaration names. It adds a
   theorem to the environment **only after** `check_theorem` succeeds. Metadata,
   names and expressions never count as declarations. Success requires clean
   EOF and a nonempty declaration set. Any error propagates immediately;
   there is no second route to exit 0. Tests include multiple theorems, an
   invalid second proof, a shared variable escaping its scope and truncated
   or unsupported suffixes, also run against the release binary.

## Universes in `src/level.rs`

Each theorem has a fresh `Scope`. Formal parameters are simultaneously
substituted by distinct symbolic variables in declaration order. The general
substitution takes exactly one normal form per formal; actual arguments are
not recursively resubstituted. The iterative walk memoizes raw
level IDs only inside that substitution. Both operands must be in scope
even for `imax u 0`. No unused open syntax acquires a global meaning.

A normal form is a sorted maximum of guarded atoms, empty for zero. Guards
are sets of parameters required to be positive. An atom is zero if inactive;
otherwise it is a positive constant or `variable + offset` with that variable
in its guard. Thus activation and positive value coincide.

- A parameter contributes itself guarded by its own bit. Successor adds one
  to every offset and includes unconditional one, even when all atoms vanish.
- `max` takes the union. `imax u v` is zero when `v` is zero and `max u v`
  otherwise. Keep `v` and conjoin each guard in `u` with each guard in `v`.
- Discard an atom only if another requires a subset of its guard and covers
  its value: the same variable at least as high, or a constant covered by
  the other's minimum active value. Sorting then gives structural comparison.
  No finite sampling is used for acceptance. For necessity, activate just
  the tested guard: a constant must be covered with all active variables at
  one; a variable must be covered as it grows arbitrarily above the others.
- Intern equal forms as one sort identifier within this theorem; zero is
  reserved for `Prop`. This identifier is **not** a numeric universe height.
  More than 64 formal parameters, checked offset overflow or exhaustion of
  4,000,000 work units (one plus current atom count per insertion attempt
  or memoized result) declines rather than guessing equality.

`small_levels_match_natural_numbers` compares all depth-two expressions on
two parameters with direct evaluation on 25 assignments, including equality
classes. `simultaneous_universe_substitution` checks non-recursive replacement,
zero and arity. `deep_shared_levels_and_limits` exercises a 50,000-node DAG.
The [Lean comparison](../tests/fixtures/README.md) checks a real export.

## Checked theorem references (LEAN-12)

`const` contains exactly a non-anonymous name and a list `us`. The decoder
checks table references even in unused syntax. Declaration order is checked
at **use**: allocating syntax does not introduce a declaration. In `infer`,
the current theorem and all later ones are absent from the environment.
Only earlier checked theorem types are available, never an axiom, definition
or an inductive group's provisional signature. Theorems are proofs here, not
types. There is no unfolding path: neither a body nor a reduction can bypass
the reference check. Definitions and opaque declarations still decline.

`Scope::with_arguments` checks exact arity and normalizes every actual in
the caller, including arguments for unused parameters. `bind` pairs results
with the callee's distinct formals in order. `check_prop` then reads the
callee's closed type in an empty term context under that substitution, with
a fresh level memo but the caller's sort interner and work budget. Thus
identically spelled parameters cannot capture actuals, unrelated sort IDs
cannot compare equal, and the caller's substitution and memo are restored
before checking the next operand. No body is rechecked or assumed valid
from its type alone.

`constant_matches_inline_proof_under_simultaneous_substitution` compares a
reference at `(v, succ u)` with the explicit lambda on matching and mismatched
types. `checked_constant_order_and_stream` exercises declaration order and
invalid suffixes. `checked_constant_proposition_argument` checks the type of
the identity applied to `P → P` and rejects both ill-scoped endpoints.

AC-1: Check differential and adversarial cases, complete streams and bounded
implementation obligations. Test: `cargo test --locked --workspace && bash scripts/check-proof.sh`

AC-2: Replay all public cases against `059fd5c` as `BASE` and the release
candidate as `HEAD` (variables as in the paired replay section). Require a
valid acceptance gain without wrong or lost verdicts or errors. Test: `set -o pipefail; python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD" | grep -E 'good: unsupported: .* -> accepted$'`

AC-3: Check theorem and polymorphic identity references; reject forward,
self, arity and scope errors. Test: `bash scripts/check-release.sh target/release/leanfish`

## Typing rules in `src/kernel.rs`

Contexts list binder types oldest first; `#0` is the newest variable. A
stored type is relative to the context **before** its binder. The context is
well formed if each entry is a scoped `Sort`, a `Var(j)` referring in that
prefix to a variable of some sort, or an `Arrow` as defined below. The empty
context is well formed.

- **Domains.** `check_domain` admits `Sort u` or `#j` when `type_universe`
  finds a sort by lookup. Inference gives `Sort u : Sort (succ u)`.
  Neither a proof variable nor a lambda is a type here.
- **Proposition arrows.** As a domain or type argument, a product of two
  variables is supported when the first has type `Prop` and the second has
  type `Prop` after adding a proof of the first. Thus the product has sort
  `Prop`, and the second cannot be that proof. Store `Arrow(i,j)` with both
  indices relative to the outer context, removing the proof binder from the
  second. Lift both on lookup. As a result type, expand the arrow into the
  reversed vector `[Var(j + 1), Var(i)]`.
- **Propositions.** In `check_prop`, a variable is a proposition
  precisely when lookup gives `Prop`. A product `∀ x : A, B` is a proposition
  when `A` is an admitted domain and `B` is a proposition after adding `A`
  (impredicative product formation: `imax u 0 = 0` for every domain level).
  `Prop` itself is not a proposition, nor is an arbitrary type in `Sort u`.
- **Variable.** `infer` starts in the shared context after formation succeeds.
  The type of `#i` is exactly the result of lifted lookup; absence is invalid.
- **Introduction.** For `fun x : A => t`, check `A` in the old context,
  extend by `A` and infer `t : B`. Restore the old context and return
  `∀ x : A, B`. Both inferred and declared types are vectors in reverse
  order: `[result, innermost domain, …, outermost domain]`. Each component
  is relative to the binders outside it. A singleton has no function domain.
- **Application.** Infer `f : ∀ x : A, B` and `a : A` in the same context.
  `apply` in `src/context.rs` requires a nonempty codomain and compares the
  entire argument type with `[A]` (expanded for an arrow) before substituting.
  Truncate to the returned length and expand any arrow result. For a `Sort`
  domain the argument must be a type variable `#k` of that same sort or a
  checked proposition arrow for `Sort 0`. For other domains it can be a term:
  no type in this fragment can
  mention that term, but removing the binder still changes indices.

At depth `d` under the removed binder (zero at the next domain), sorts
and indices below `d` are unchanged. Indices above `d` decrease by one.
An index equal to `d` denotes the removed variable: replace it with `k + d`
to avoid capture, lifting both endpoints for an arrow replacement. Decline
arrow replacements into vectors already containing arrows. Fail if this
needs a missing variable, a proof as a type,
or an overflowing index. A failed substitution discards the whole inference.

`check_theorem` requires structural equality of the two complete vectors,
independent of names or `ExprId`. Both traversals are iterative; `infer`
uses frames to return from lambda bodies and to visit both operands of an
application in order. There is no judgment cache,
conversion oracle, reduction or implicit axiom. For example expression 1 in
the fixture denotes `P` in the inner annotation but `h` in the body. The type
of `h` was stored as `Var(0)` and becomes `Var(1)` in the body.

### Paired binders (LEAN-5)

The two walks would start empty. While the next product and lambda have
the same domain ID, `check_theorem` checks that domain once before extending
their common context. Inductively, both separate walks would see the same
arena node in exactly this context and push the same entry. A failure here
is the type walk's own error. No proof-only check moves ahead of formation.

At the first mismatch or other shape, `check_prop` checks the entire remaining
type, returning only the reversed suffix and restoring the shared context.
`infer` checks the remaining proof there, including any applications. The
full vectors would append the same reversed prefix to both results, so
comparing the residual vectors is equivalent. Different IDs can still give
equal types. No context survives the theorem.

`paired_binders_match_separate_walks` compares exact results against starting
both walks separately on 4,096 combinations of domains and tails, including
distinct IDs for `#0`, scope errors, applications and unsupported products.
This is a differential test, not a formal proof of the traversal.

AC-1: Check shared domains once and preserve formation, inference, diagnostics
and stream validation. Test: `cargo test --locked --workspace`

## Machine-checked obligations

On x86-64 Linux with rustup, Rust 1.100.0, Cargo's bin directory on `PATH`,
and network access for installation, run from the root:

```sh
cargo install kani-verifier --version 0.69.0 --locked
kani setup
bash scripts/check-proof.sh
cargo test --locked lookup_lifts_dependent_binder
```

The script checks the Kani version and runs four harnesses sequentially
on `src/context.rs`, `src/level/atom.rs` and `src/level/substitution.rs`
(4 GiB virtual memory per process, GNU `timeout` at 120 s
per harness). Only the harnesses and arbitrary input generator need `cfg(kani)`;
they call production code. Kani 0.69.0 uses CBMC 6.11.0 here. Check for zero
failed checks and four satisfied covers for lookup, five for application and
three each for levels and bindings.
A failed assertion fails the script.

### `lookup_selection_and_lift`

For **every** prefix length `0 ≤ n ≤ 8` of eight symbolic `BinderType`s and
every 64-bit `usize` index `i`, with unrestricted `usize` payloads:

- If `i ≥ n`, the result is `None`, including when `i + 1` would overflow.
- Otherwise select entry `n - 1 - i`. For `Sort(s)` return `Some(Sort(s))`.
  For `Var(j)` return `Some(Var(j + i + 1))` if representable, else `None`.
  For `Arrow` apply that lift to both indices or fail on either overflow.

The specification subtracts in a different order from the implementation
and computes the expected sum in `u128`, then converts back. The sole input
restriction is the array bound: this includes all well-formed contexts of
these lengths and also malformed entries. The covers witness the maximum
index, a sort, overflow and a nontrivial successful lift at depth eight.
Removing the lift failed both the symbolic assertion and the concrete
regression (stored `Var(0)` instead of `Var(1)` immediately after introduction).

### `application_and_substitution`

For all function type lengths `0..=5`, argument type lengths `0..=2` and
optional replacements, including arbitrary `BinderType` entries and
all 64-bit payloads, `apply` returns `None` for a missing domain or codomain,
a mismatched argument vector, or a substitution failure as
defined above. Otherwise it returns the old length minus one, and every
component of that prefix equals the specified substitution. The harness
checks positions from the result outward, computing depth from position
and checking the lifted sum in `u128`. It uses unwind bound 6. Covers
witness mismatch, overflow, simultaneous lifting under at least two binders
with lowering and preservation, lowering for a non-variable proof and
successful substitution of an arrow below a binder.
Neither harness's length bounds are imposed by the executable.

### `exact_simultaneous_bindings`

For all formal and actual counts through four and symbolic `u32` names and
payloads, the production `bindings` iterator exists exactly for equal lengths
and emits each original pair in position order and nothing more. Covers
include both arity errors and a swap. This checks positional pairing, not
normalization of arguments, map insertion, environment lookup or restoration.

### `guarded_level_rules`

For two well-formed atoms over two parameters, arbitrary `u32` offsets and
parameter values, Kani checks that dominance implies pointwise inequality,
that increment with unconditional one gives successor or detects overflow,
and that guarding the left atom by the right and keeping the right gives
natural-number `imax`. The evaluation specification uses `u64`. This does
not verify entire normal forms, set minimization, substitution, interning,
or completeness of equality.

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
Exit 2 declines other format versions, universe resource limits,
mutual groups, general product domains, axioms, definitions, opaque declarations,
quotients, inductives, recursors, applications in types, general product terms,
computed types as `Sort` arguments, lets, projections,
literals and expression metadata. Before declining a recognized 3.2.0 record,
the decoder checks its name, level and expression references against the
tables so far, including nested inductive declarations and recursor rules.
`bad_references` mutates these fields independently. A decline does not imply
that non-reference fields, group semantics or typing were validated. Unknown
record shapes are malformed. There is no support
yet for general term substitution, reduction or general
definitional equality.

## Paired Arena replay (LEAN-9)

Use the operator's paired reports for published revisions, including Mathlib.
For a local replay set `ARCHIVE` to the frozen `cb9adefe` public tarball,
`BASE` and `HEAD` to the two release executables. The script runs both on
identical stdin, outside the checker. It distinguishes malformed inputs from
typing rejections. A change of decline reason is not a completed proof.

AC-2: Require all 493 public cases, no wrong decisions, lost correct decisions,
crashes, timeouts or promotion of a malformed rejection to a typing claim.
Test: `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`

### Independent operator comparison (C-9)

See `factory board read --topic LEAN-9`, posts P-259 and P-260. The operator
rebuilt base `a2d52e80cbe30dce4dd42e51a131f2f8afcb7b17` and measured head
`c4f50c0840993083d150db6a1ec97fa2fe0f77a3` offline in image `9c31bcfff206`.
These results apply to that pair, not to the later documentation revision,
which needs its own paired run. For the local replay above, build each with
`cargo build --release --locked` and use `cb9adefe/lean-arena-tests.tar.gz`
(SHA-256 `724fa9f521ab5dfe29cae682312253dbb7eb2a58fb99bf2445771cd2145e5d6a`).
The private run excluded nine other large valid inputs. No public submission
was made.

All 493 verdicts were unchanged. Both revisions declined all 258 valid inputs
and rejected 5 of 235 invalid inputs (2 `invalid`, 3 `malformed`), declining
the other 230. AC-2's regression checks passed for this pair: no wrong accepts
or rejects, gained or lost decisions, malformed reclassifications, crashes,
timeouts or other errors.

| First reason for decline | Base | Measured head |
| --- | ---: | ---: |
| Universe level | 420 | 0 |
| Expression | 57 | 414 |
| Declaration | 8 | 70 |
| Format | 2 | 2 |
| Axiom | 0 | 1 |
| Product domain | 1 | 1 |
| Total | 488 | 488 |

The 420 level stops moved to expressions (357), declarations (62) and an
axiom (1). Of the 414 expression stops, 411 were `const` (212 valid, 199
invalid) and 3 were `letE`. Separately, full Mathlib still declined: prefix
checks moved the first blocker from a universe parameter on line 4 to the
constant `Zero.{u}` on line 12, before the first inductive on line 81.
This is prerequisite progress, not a new completed proof.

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
