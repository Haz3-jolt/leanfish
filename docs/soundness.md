# What a successful run means

**Target, not a proved theorem:** exit 0 implies a completely decoded stream
and a derivation for every declaration, in its actual context, with no imported
axioms. Only the [bounded export profile checks](export31.md), the bounded
lookup, application, parameter pairing, level, prefix and let lemmas below,
the [definition lemmas](definitions.md), [scoped product steps](products.md),
the [inductive telescope lemma](inductives.md), selected [structure](structures.md)
and [enumeration rules](enumerations.md), [singleton elimination and motive
universe checks](singletons.md) and [bounded indexed schema checks](indexed.md)
are machine-checked.
Separate bounded proofs cover [recursive fields and operands](recursive.md)
in production and [function eta](eta.md) in the test/Kani-only module.
The rest of this document describes the implementation and its test obligations.

## From bytes to declarations

The main input profile is a subset of the Lean Language Reference, §28.1, *Lean
Export Format*, NDJSON 3.2.0. The [fixture](../tests/fixtures/README.md) pins
the exporter. Its distribution includes `LeanExport/Basic.lean`,
`LeanExport/Scan/Writer.lean` and `LeanExport/Parse.lean` under `src/lean`.

1. `src/main.rs` passes locked stdin to `check_export` (`src/lib.rs`).
   `Decoder::next_record` (`src/export.rs`) reads one UTF-8 line at a time.
   It accepts a complete final JSON object without a trailing newline. Only a
   zero-byte read yields `None`; blank lines, broken JSON, extra values and
   read errors are malformed. `incremental_shared_decode` withholds the next
   line and even EOF; `read_error_after_valid` injects an error after each kind of declaration.
2. `Line` and `Object` require the supported object shapes, not positional
   arrays, with no duplicate, missing or extra fields. The first and only
   `meta` header must contain `format.version` equal to `3.2.0` or
   [exactly `3.1.0` with a narrower record set](export31.md), string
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
   `instImplicit` before discarding both. In 3.2.0, `letE` requires a known `name`,
   earlier `type`, `value` and `body` IDs, and boolean `nondep`. Only `false`
   is supported. The 3.1.0 profile declines `letE`. `bvar` stores a relative index, not
   a typing judgment. Even unused nodes must decode; open syntax need not be
   closed in isolation. Each use must be checked in its context, including
   the exact prefix match described below for theorems only.
5. For `thm` and `def`, name zero denotes the anonymous name. `type` and `value` already exist,
   `levelParams` lists distinct non-anonymous names and `all` contains
   exactly the declaration's own name.
   `check_export` rejects repeated canonical names across all kinds. It adds
   a theorem or definition signature to the shared environment **only after**
   `check_declaration` succeeds. Polymorphic 3.1.0 declarations use only the
   simple checker, without product retry. A 3.2.0 inductive must independently pass
   structural validation and one of the [field-bearing structure](structures.md),
   [closed singleton](singletons.md), [enumeration](enumerations.md),
   [indexed](indexed.md) or [direct recursion](recursive.md) schemas.
   `CheckedGroup::publish` preflights the family, all constructors and the
   recursor before inserting any signature. Metadata,
   names and expressions never count as declarations. Success requires clean
   EOF and a nonempty declaration set. Any error propagates immediately;
   there is no second route to exit 0. Tests include multiple theorems, an
   invalid second proof, a shared variable escaping its scope and truncated
   or unsupported suffixes, also run against the release binary.

## Universes in `src/level.rs`

Each declaration has a fresh `Scope`. Formal parameters are simultaneously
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
- Intern equal forms as one sort identifier within this declaration; zero is
  reserved for `Prop`. This identifier is **not** a numeric universe height.
  More than 128 formal parameters, checked offset overflow or exhaustion of
  4,000,000 work units (one plus current atom count per insertion attempt
  or memoized result) declines rather than guessing equality.

`small_levels_match_natural_numbers` compares all depth-two expressions on
two parameters with direct evaluation on 25 assignments, including equality
classes. `simultaneous_universe_substitution` checks non-recursive replacement,
zero and arity. `deep_shared_levels_and_limits` exercises a 50,000-node DAG.
The [Lean comparison](../tests/fixtures/README.md) checks a real export.
See [wide scopes](wide-levels.md) for the mask choice, substitution tests
and differential results across the 64-bit boundary.

## Checked constant references (LEAN-12)

`const` contains a name and a list `us`. Name zero follows the same signature
lookup and duplicate checks as other definition names. The decoder
checks table references even in unused syntax. The 3.1.0 profile declines
constants after these checks. In 3.2.0, declaration order is checked
at **use**: allocating syntax does not introduce a declaration. In `infer`,
the current declaration and all later ones are absent from the environment.
Only signatures of checked theorems, safe definitions and complete inductive
groups are available, never an axiom, opaque declaration or a provisional member.
The table stores no bodies. For a verified safe definition syntactically
`fun (x : Sort u) => x`, the signature records `u` for the structure
parameter check only. There is no general unfolding path. Checked recursor
descriptors authorize only [unary structure elimination](structures.md#publication-and-downstream-use)
in a definition,
[restricted enumeration use](enumerations.md#downstream-use) or
[reflexivity computation](indexed.md) in a definition. Closed singleton
recursors carry no descriptor. General structure and direct recursion markers
do not authorize reduction.

`Scope::with_arguments` checks exact arity and normalizes every actual in
the caller, including arguments for unused parameters. `bind` pairs results
with the callee's distinct formals in order. `definition::signature` reads the
callee's closed type in an empty term context under that substitution, with
a fresh level memo but the caller's sort interner and work budget. Thus
identically spelled parameters cannot capture actuals, unrelated sort IDs
cannot compare equal, and the caller's substitution and memo are restored
before checking the next operand. No body is rechecked or assumed valid
from its type alone. The result is reversed into inference order. At a constant
type head, `type_head` uses the same lookup and argument checks. After
checking any leading lets in a fresh stack, a closed signature here is
either a product (not a sort) or a sort. Reject the former
as a type and decline the latter because type aliases are not represented.

`constant_matches_inline_proof_under_simultaneous_substitution` compares a
reference at `(v, succ u)` with the explicit lambda on matching and mismatched
types. `checked_constant_order_and_stream` exercises declaration order and
invalid suffixes. `checked_constant_proposition_argument` checks the type of
the identity applied to `P → P` and rejects both ill-scoped endpoints.
`callback_error_restores_caller_scope_and_memo` checks the saved memo and
an uncached parameter after a callee fails under a nonidentity substitution.
`checked_definition_references` and `validate_constants_before_declining_type_aliases`
exercise mixed declarations, non-propositional signatures and type positions.

AC-1: Check differential and adversarial cases, complete streams and bounded
implementation obligations. Test: `cargo test --locked --workspace && bash scripts/check-proof.sh`

AC-2: Replay all public cases against `3357e9e31cf776a44a87d69b80680e2bfba63657`
as `BASE` and the release candidate as `HEAD` (executables as in the paired
replay section). This baseline includes wide universes, scoped products, safe definitions and inductive
structural validation, including the rejections of tutorials 047–049. Require a valid
acceptance gain without wrong or lost verdicts or errors. Test: `set -o pipefail; python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD" | grep -E 'good: unsupported: .* -> accepted$'`

AC-3: Check theorem and polymorphic identity references; reject forward,
self, arity and scope errors. Test: `bash scripts/check-release.sh target/release/leanfish`

## Typing rules in `src/kernel.rs`

The rules below describe `check_simple`. A product-domain decline from
this walk or [simple definition typing](definitions.md) restarts the entire
judgment under the [scoped product rules](products.md). `Simple::binder`
remembers a product domain even when the compact proposition-arrow rule
succeeds, so a later decline also triggers the restart. Neither successful
checks nor invalid judgments are retried.
For [polymorphic 3.1.0 declarations](export31.md), the simple walk's
decline is final: the retry could introduce an incompatible implicit `imax`.
The scoped retry does not reuse the prefix cache or a partial typing result.
It validates constant lookups and universe arguments but declines rather than
interning a constant. A product used only as a theorem term does not by
itself trigger this fallback.

Contexts list binder types oldest first; `#0` is the newest variable. A
stored type is relative to the context **before** its binder. The context is
well formed if each entry is a scoped `Sort`, a `Var(j)` referring in that
prefix to a variable of some sort, or an `Arrow` as defined below. The empty
context is well formed.

- **Domains.** `check_simple_domain` admits `Sort u` or `#j` when `type_universe`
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

`check_simple` requires structural equality of the two complete vectors,
independent of names or `ExprId`. Both traversals are iterative; `infer`
uses frames to return from lambda bodies and to visit both operands of an
application in order. There is no judgment cache,
conversion oracle or implicit axiom. For example expression 1 in
the fixture denotes `P` in the inner annotation but `h` in the body. The type
of `h` was stored as `Var(0)` and becomes `Var(1)` in the body.

### Checked lets (LEAN-20)

For `let x : A := v; b`, `Lets::head` in `src/kernel/lets.rs` substitutes
outer bindings into `A` and `v` first. Check `A` as a simple domain and
require `v` to be a sort or variable of exactly that type, even if `b`
ignores `x`. Neither can refer to `x`. More complex values and lets inside
the annotation decline. The body is checked as `b[v/x]` (zeta), not as
an unchecked replacement for the original term.

The substitution stack stores only already substituted `Atom` values (sorts
and variables) with the number of ordinary binders at insertion. Other heads,
including constants and their universe arguments, are borrowed from the arena.
At each variable, visit bindings newest first.
With `d` intervening ordinary binders, preserve indices below `d`, lower
larger ones by one and continue, or replace `#d` by the stored sort or by
the stored variable lifted by `d`. Stop at replacement: outer lets have
already been removed from it. No let enters the ordinary context or prefix
cache. A shared let domain ends the paired walk. Domain-local bindings end
before the body; an application restores the enclosing stack before its
argument and uses the reduced argument for dependent substitution.
Definitions reduce the declared type and infer the value with separate let
stacks. A product in the value is checked at its reduced head with the
enclosing bindings, not by restarting at the root of the value.
The compact proposition-arrow rule reads the two variable indices directly,
so it declines under active let bindings. Otherwise `let X : Type := Prop; X → X`
could be mistaken for `P → P` under `P : Prop` (`proposition_arrow_cannot_capture_a_let`).
The direct recursion schema matches syntax without zeta reduction. Both
the checker and pinned Lean reject a let wrapped around `Tally.start`'s
result or the `Tally.tick` computation rule
(`recursive_schema_rejects_let_wrapped_results_and_rules`).
For closed singletons, a let around the family sort requires reduction and
is declined. The constructor result and computation rule must still match
the exact schema (`singleton_declarations` and `singleton_reference`).
Structure field formation and schema matching decline let nodes rather than
substituting unchecked bindings. One-field structure elimination also reads
raw argument indices, so all four argument frames must have been saved at
let depth zero (`structure_rules_do_not_skip_let_bindings`).
Enumeration reduction likewise requires zero saved let depth for the motive,
every minor and the major. A let local to the recursor head ends before
resuming inference at the selected minor (`enumeration_argument_scopes`).
The indexed schema and computation check also decline let nodes rather
than reading their bodies without checking the bindings
(`indexed_rules_and_computations_do_not_skip_lets`).
`let_and_constant_scopes` checks
that a referenced declaration gets its own let stack and that a let cannot
hide a self-reference, wrong universe arity or unsupported type alias.
The separate scoped product retry starts from the original declaration
without this stack. It declines any let it encounters, even if the body
ignores the binding (`scoped_product_does_not_skip_let_checks`).

`let_sort_and_dependent_identity` checks the three tutorial judgments:
`let X : Type := Prop; X` has type `Type`, `let X : Type := Prop; fun y : X => y`
has type `Prop → Prop`, and the former let reduces to `Prop` in a type.
`let_matches_lambda_application` compares variable lets with explicit lambda
applications under up to five binders. `tests/cli/lets.rs` exercises theorem
uses and invalid companions, including unused values and trailing input.
`tests/cli/definitions.rs` pairs the three judgments with invalid definitions
and checks a product under a let against both the right and wrong universe.

AC-1: Require the paired positive and negative stdin checks, differential
tests and implementation proofs. Test: `cargo test --locked --workspace && bash scripts/check-proof.sh`

### Paired binders (LEAN-5)

The two walks would start empty. While the next product and lambda have
the same non-let domain ID, `check_simple` validates or reuses that domain once before extending
their common context. Inductively, both separate walks would see the same
arena node in exactly this context and push the same entry. A failure here
is the type walk's own error. No proof-only check moves ahead of formation.

At the first mismatch or other shape, `check_prop` checks the entire remaining
type, returning only the reversed suffix and restoring the shared context.
`infer` checks the remaining proof there, including any applications. The
full vectors would append the same reversed prefix to both results, so
comparing the residual vectors is equivalent. Different IDs can still give
equal types. Only the restricted chain below can survive the theorem.

`paired_binders_match_separate_walks` compares exact results against starting
both walks separately on 4,096 combinations of domains and tails, including
distinct IDs for `#0`, scope errors, applications and unsupported products.
This is a differential test, not a formal proof of the traversal.

AC-1: Check shared domains once and preserve formation, inference, diagnostics
and stream validation. Test: `cargo test --locked --workspace`

### Binder-prefix reuse (LEAN-10)

`check_export` creates one append-only chain for this stream. Every theorem
still creates a fresh `Scope` before using it. Only the empty universe binding
list is eligible, and the only keys are literal `Sort 0` and `BVar(j)` with
the exact index. Even a nonzero level ID normalizing to zero falls back:
the checker must validate all parameter references and charge the usual
normalization budget. `Scope::sort` on literal zero returns zero without
changing that budget, memo or sort interner. No theorem-local IDs are stored.

Each theorem starts at the empty prefix. Slot `p` represents the unique
parent `rows[..p]` **only** because the walk reached it through `p` exact
matches or validated extensions. All domains at that slot collide. The
stored entry is itself the complete domain key: `Sort(0)` or `Var(j)`.
Only `check_simple_domain` success at the end of the chain can append a row. No
replacement is allowed. A different key, ineligible domain or full chain
on extension copies just the matched rows into local storage. This domain
and all remaining binders then use ordinary validation, never rejoining
at an equal depth. The cache reserves at most 1,024 rows (24 KiB on x86-64)
plus the vector header and limit; this does not bound local checking memory.

The historical cache also copied the prefix at the end of every successful
paired walk. When both tails are variables we can instead borrow `rows[..p]`:
neither lookup mutates the context. Check the goal is a proposition first,
then infer the proof variable with lifting and compare the two singleton
types directly. This avoids replay and allocating two result vectors, not
either judgment. All other tails still use `check_prop` then `infer` on
private storage. Product domains always fall back, so no `Arrow` is stored.
Constant tails still use the checked declaration map and the caller's scope.
No theorem verdict or proof suffix is cached.

`paired_binders_match_separate_walks` compares enabled, disabled and separate
walks, including exact errors. `prefix_cache_*` tests exercise collisions,
shorter prefixes, scope changes, invalid tails, capacity and stream isolation.
For test-only counts run `LEANFISH_DIAGNOSTIC_INPUT=tests/fixtures/identity.ndjson
cargo test --locked --lib prefix_cache_diagnostics -- --ignored --nocapture`.
On the local v1.0.0 shared and projections streams, disabled → enabled domain
checks were 382,976 → 33 and 732,160 → 64 respectively; each borrowed 16,896
tails. These are not frozen-workload instruction results.

AC-2: On the published draft require `git merge-base --is-ancestor "$BASE" "$HEAD"`
with the current PR base and published head. A moved base requires a fresh
provider checkout. Fail on missing or stale CI, VF-6 or operator-relayed VF-9
and VF-8 reports for this pair. Require the same VM and frozen release recipe,
revision, executable, input and protocol hashes, all six controls on each arm,
12 interleaved retired user instruction samples per arm per workload, medians,
time, peak RSS and verdicts. Refresh on either revision change; do not dispatch
duplicates. Test: LEAN-10 published ancestry and matched-head instruction guard

AC-3: Apply the [independent guard](performance.md#ac-3-matched-head-instruction-guard)
separately to genuine and synthetic results. Require a supported VF-9 gain,
no supported VF-8 regression, unchanged coverage and correct verdicts including
paired Arena replay. Hold incomplete evidence; report and discard a losing
candidate. No timing substitution or pooling. Test: LEAN-10 VF-9/VF-8 retention review

## Machine-checked obligations

On x86-64 Linux with rustup, Rust 1.100.0, Cargo's bin directory on `PATH`,
and network access for installation, run from the root:

```sh
bash scripts/setup-kani.sh
bash scripts/check-proof.sh
cargo test --locked lookup_lifts_dependent_binder
```

LEAN-50 AC-1: With a read-only default rustup home, setup and proofs use
`target/rustup` while workspace checks keep the provisioned toolchain.
Test: `bash scripts/test-kani-setup.sh`

`scripts/check-proof.sh` checks the Kani version and runs harnesses sequentially with
`kani` on inductive arity, enumeration rules, context, level atoms, universe
bindings, structure schema and recursive fields, and with `cargo kani` on
the library including indexed and structure checks, enumeration use and
the shared recursor universe check (4 GiB virtual memory per
process, GNU `timeout` at 120 s per harness).
The [eta harnesses](eta.md) exercise a test/Kani-only module; the recursive
field checks (`only_uniform_direct_fields`, `recursive_calls_in_field_order`)
exercise `src/export/recursive/field.rs`; `direct_call_operand` exercises
the production matcher for a recursive argument.
Kani 0.69.0 uses CBMC 6.11.0 here. Check for zero
failed checks and four satisfied covers for lookup and each prefix and let harness,
five for application, three each for `guarded_level_rules`,
`exact_simultaneous_bindings` and `complete_signature`, and two each
for `counts_leading_products`, `wide_parameter_rules` and `product_universes`.
The five [scoped product harnesses](products.md) have fifteen covers in total.
The six [structure harnesses](structures.md) have fifteen covers;
the shared `motive_universes` harness has three more.
The two test-only [projection harnesses](projections.md) have six covers.
The four [enumeration harnesses](enumerations.md) have eleven covers.
The two eta harnesses have seven covers and the two recursive-field
harnesses have three. The operand harness has three more.
The two [export profile harnesses](export31.md) have five.
The three [indexed harnesses](indexed.md) have eight covers.
The [singleton elimination harness](singletons.md) has four covers.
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

### `wide_parameter_rules`

For any two slots and any probe position in 0–127, Kani checks that
`Atom::parameter` has exactly its own bit in its variable and guard and
offset zero. One parameter dominates another exactly when their slots agree.
`when_positive` keeps the first variable, has offset zero and contains
exactly the union of the two bits. The original dominates that guarded atom;
the converse holds exactly for equal slots. Two covers cross the word boundary
and reach slot 127. This assumes the range check in `Scope::new`; it does not
verify the name map or traversal.

### `guarded_level_rules`

For two well-formed atoms over two parameters, arbitrary `u32` offsets and
parameter values, Kani checks that dominance implies pointwise inequality,
that increment with unconditional one gives successor or detects overflow,
and that guarding the left atom by the right and keeping the right gives
natural-number `imax`. The evaluation specification uses `u64`. This does
not verify entire normal forms, set minimization, substitution, interning,
or completeness of equality.

### `prefix_reuse_matches_validation`

For arbitrary rows of length 1–8, any occupied slot and two independently
chosen eligible domains (including arbitrary `usize` indices), run production
`PrefixCache::step` first at the end of the parent prefix, then on the
occupied slot after storing the validated result. An invalid first domain
cannot append. A probe hits exactly when fresh `check_simple_domain` in the same
prefix succeeds with that entry; otherwise it falls back. The sort callback
asserts literal zero and returns zero, modeling only that branch of `Scope::sort`.
Covers witness invalid insertion, collision, zero and a depth-eight variable hit.

### `borrowed_tail_checks_both_variables`

For arbitrary rows of length 0–8 and arbitrary goal and proof indices,
`check_variable_tail` succeeds exactly when lookup gives `Sort(0)` for the
goal and `Var(goal)` for the proof. Covers witness depth-eight success, an
unbound proof, a wrong type and a matching proof with an invalid goal.
Neither lemma proves the traversal maintains the parent invariant, cache
lifetime, eligibility dispatch or allocation behavior.

### `binding_requires_matching_type` and `nested_zeta`

For 0–8 arbitrary context entries, a supplied declared type, and either an
arbitrary variable or a sort with a modeled successor result, Kani checks
that `checked_binding` returns exactly the current depth and value iff the
lifted lookup or successor succeeds and matches the declaration. For two
ordered let depths and an arbitrary variable, `nested_zeta` compares
`substitute` against the two original variable positions, counting removed
binders and computing lifts in `u128`, including overflow. Sort replacements
use level zero. These lemmas do not prove annotation formation, universe
normalization, stack traversal and restoration, or arbitrary-length composition.

## Limits and trust

The proof assumes valid Rust slices and enum representations and trusts Kani's
Rust translation, its toolchain, CBMC and solver. It is not a proof about
optimized machine code. The application lemma assumes supplied type vectors
and a supplied variable index; it does not establish that inference computes
these correctly. Larger lengths, context construction, decoding, arena IDs,
declaration handling, formation, inference frames, vector truncation and the
theorem comparison are not verified. We rely on the stated rules matching Lean,
Rust and its standard library, Serde/JSON, compilation, OS I/O, hardware and
sufficient memory. No consistency, resource bound or full Lean result follows.

Malformed input and invalid derivations both exit 1 with distinct diagnostics.
Exit 2 declines other format versions, universe resource limits,
mutual groups, axioms, unsafe or partial definitions, opaque declarations,
quotients, inductives outside the [supported schemas](inductives.md), recursive
reduction, type aliases, lets outside the fragment above, projections,
literals and expression metadata. Outside the scoped product fragment the
checker also declines applications in types, general products as theorem terms and
computed types as `Sort` arguments. Before declining a recognized 3.2.0 record,
the decoder checks its name, level and expression references against the
tables so far, including nested inductive declarations and recursor rules.
See [inductive structure and its bounded telescope proof](inductives.md) for
the common checks that precede the separate semantic judgment.
`bad_references` mutates these fields independently. A decline does not imply
that non-reference fields, group semantics or typing were validated. Unknown
record shapes in 3.2.0 are malformed; out-of-profile 3.1.0 tags decline.
There is no support yet for general term substitution, reduction or general
definitional equality.
The [typed function eta step](eta.md) is a tested prerequisite, not a
release conversion path.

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
constant `Zero.{u}` on line 12, before Zero on line 43 and Add on line 81.
This is prerequisite progress, not a new completed proof.

### Local let replay (LEAN-20)

With general structure admission on `eef75463ee49` as `BASE`, adding checked lets
changes only three verdicts on `cb9adefe`: the following valid definitions
move from expression declines to acceptance. Valid accepts rise from 64 to
67 of 258, rejections stay at 69 of 235 (41 invalid and 28 malformed) and
declines fall from 360 to 357. There were no wrong or lost decisions or
errors. Both builds accept `066_PBox` and `044_natDef`, reject `014_selfProof`
as an unknown constant and report inconsistent recursor parameters on
`116_reflOccLeft` and `117_reflOccInIndex`. The largest remaining decline
reasons are `expression` (36 valid, 35 invalid) and `structure formation or
field` (46 valid, 14 invalid).
Independent paired measurement and full Mathlib are
separate operator checks.

```sh
set -euo pipefail
let_replay() {
    python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"
    tar xOzf "$ARCHIVE" good/renovation/066_PBox.ndjson | "$HEAD"
    tar xOzf "$ARCHIVE" good/tutorial/044_natDef.ndjson | "$HEAD"
    for case in 116_reflOccLeft 117_reflOccInIndex; do
        status=0
        reason=$(tar xOzf "$ARCHIVE" "bad/tutorial/$case.ndjson" | "$HEAD" 2>&1) || status=$?
        [[ $status == 1 && $reason == 'malformed: inconsistent recursor parameters' ]]
    done
    for case in 033_letType 034_letTypeDep 035_letRed; do
        status=0
        reason=$(tar xOzf "$ARCHIVE" "good/tutorial/$case.ndjson" | "$BASE" 2>&1) || status=$?
        [[ $status == 2 && $reason == 'unsupported: expression' ]]
        tar xOzf "$ARCHIVE" "good/tutorial/$case.ndjson" | "$HEAD"
    done
    status=0
    reason=$(tar xOzf "$ARCHIVE" bad/tutorial/014_selfProof.ndjson | "$HEAD" 2>&1) || status=$?
    [[ $status == 1 && $reason == 'invalid: unknown constant' ]]
}
let_replay
```

AC-2: Require all three acceptances, rejection of the negative control,
and no lost or incorrect decisions or errors in the paired suite. Test: `let_replay`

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
