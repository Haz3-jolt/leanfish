# What a successful run means

**Target, not a proved theorem:** exit 0 implies a completely decoded stream
and a derivation for every declaration, in its actual context, with no imported
axioms. The [walkthrough](walkthrough.md) traces one successful run.
The machine-checked results are narrower:

- For ordinary declarations, Kani checks selected [export profile](export31.md),
  [definition](definitions.md) and [scoped product](products.md) steps,
  plus the lookup, application, [head beta](beta.md#implementation-proof),
  parameter pairing, universe and prefix lemmas below.
- For inductives, bounded checks cover [telescope lengths, binder relocation
  and elimination permissions](inductives.md), the selection of optional
  field domains, parts of the [structure](structures.md)
  and [singleton](singletons.md) rules, and checks on [recursive fields
  and operands](recursive.md#implementation-proof-boundary).
- For [natural literals](naturals.md), Kani checks family recognition on a
  four-signature model, decimal decoding and decrement up to four bytes,
  the successor view of authenticated small literals, individual arithmetic
  steps and preservation of a closed leaf when mapping children. These
  checks assume correct digit interning.
- For [closed `Nat.ble`](nat-ble.md), Kani checks comparison, cancellation
  thresholds and increment on canonical one- and two-digit inputs. Lean proves
  that the three equations determine the result for all naturals. Neither
  proof covers Rust authorization, digit interning or dispatch.
- [Conversion](conversion.md#verification-scope) has bounded proofs of individual
  steps. The older [enumeration](enumerations.md), [indexed](indexed.md),
  [function eta](eta.md) and [projection](projections.md) models don't prove
  the shared evaluator or the general inductive validator.
- The [declaration safety model](safety.md) checks when a proof can use a
  signature or unfold a body. It runs only in tests and Kani. The release decoder
  declines unsafe and partial definitions before checking their dependents.

See [limits and trust](#limits-and-trust) for what those proofs assume.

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
   `instImplicit` before discarding both. `bvar` stores a relative index, not
   a typing judgment. Even unused nodes must decode; open syntax need not be
   closed in isolation. Each use must be checked in its context, including
   the exact prefix match described below for theorems only. Ordinary lets
   bind only in their bodies. Lets require successful typing; projections
   require a successful [typing or recursor-copy check](projections.md).
   Either kind still pending at EOF causes a decline.
5. For `thm` and `def`, name zero denotes the anonymous name. `type` and `value` already exist,
   `levelParams` lists distinct non-anonymous names and `all` contains
   exactly the declaration's own name.
   `check_export` rejects repeated canonical names across all kinds. It adds
   a theorem or definition signature to the shared environment **only after**
   `check_declaration` succeeds. A 3.2.0 inductive must independently pass
   structural validation and [group formation and recursor reconstruction](inductives.md).
   `CheckedGroup::publish` preflights every family, constructor and recursor
   before inserting any signature. Metadata,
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
When the right operand normalizes to zero, `Scope::check_discarded` checks
the left DAG for bound parameters without constructing its atom sets.
It records a scope-only entry (`None`) after checking the children. A later
use that needs the value must still normalize that node; `None` is not zero.

A normal form is a sorted maximum of guarded atoms, empty for zero. Guards
are sets of parameters required to be positive. An atom is zero if inactive;
otherwise it is a positive constant or `variable + offset` with that variable
in its guard. Thus activation and positive value coincide.

- A parameter contributes itself guarded by its own bit. Successor adds one
  to every offset and includes unconditional one, even when all atoms vanish.
- `max` takes the union. `imax u v` is zero when `v` is zero and `max u v`
  otherwise. Keep `v` and conjoin each guard in `u` with each guard in `v`.
  `Normal::insert` returns the retained atom covering each candidate. If
  it also covers the original left atom, stop processing that atom: further
  conjunctions can only restrict its guard. Covering just the current
  conjunction does not suffice, as another right guard may be active alone.
- Discard an atom only if another requires a subset of its guard and covers
  its value: the same variable at least as high, or a constant covered by
  the other's minimum active value. Sorting then gives structural comparison.
  No finite sampling is used for acceptance. For necessity, activate just
  the tested guard: a constant must be covered with all active variables at
  one; a variable must be covered as it grows arbitrarily above the others.
- Intern equal forms as one sort identifier within this declaration; zero is
  reserved for `Prop`. This identifier is **not** a numeric universe height.
  More than 128 formal parameters, checked offset overflow or exhaustion of
  4,000,000 work units declines rather than guessing equality. Charge one
  plus the current atom count per insertion attempt. A memoized node costs
  one visit plus the size of its normal form; a scope-only entry pays the
  visit first and the atom cost only if the value is later computed.

`small_levels_match_natural_numbers` compares all depth-two expressions on
two parameters with direct evaluation on 25 assignments, including equality
classes. `simultaneous_universe_substitution` checks non-recursive replacement,
zero and arity. `deep_shared_levels_and_limits` exercises a 50,000-node DAG.
The [Lean comparison](../tests/fixtures/README.md) checks a real export.
See [wide scopes](wide-levels.md) for the mask choice, substitution tests
and differential results across the 64-bit boundary.

## Checked constant references

`const` contains a name and a list `us`. Name zero follows the same signature
lookup and duplicate checks as other definition names. The decoder
checks table references even in unused syntax. The 3.1.0 profile declines
constants after these checks. In 3.2.0, declaration order is checked
at **use**: allocating syntax does not introduce a declaration. In `infer`,
the current declaration and all later ones are absent from the environment.
Only signatures of checked theorems, safe definitions and complete inductive
groups are available. Only constructor checking sees an additional local
table of the current group's well-formed family types. Only checked safe
definitions publish a body. Shared conversion instantiates that body at the
caller's actual levels, charging for lowering and reduction. The product
checker recognizes `fun (x : Sort u) => x` from the body, not a name or
signature alone. The family and recursor carry matching checked metadata.
Computing with the recursor requires the relevant checked rule and its
spine layout. A small eliminator has no rules. Neither a bare signature,
a `Direct` marker nor a reducibility hint licenses a computation step.

`Scope::with_arguments` checks exact arity and normalizes every actual in
the caller, including arguments for unused parameters. `bind` pairs results
with the callee's distinct formals in order. `definition::signature` reads the
callee's closed type in an empty term context under that substitution, with
a fresh level memo but the caller's sort interner and work budget. Thus
identically spelled parameters cannot capture actuals, unrelated sort IDs
cannot compare equal, and the caller's substitution and memo are restored
before checking the next operand. No body is rechecked or assumed valid
from its type alone. The result is reversed into inference order. A constant
in a type goes through [shared inference](products.md) instead. `enter_sorts`
binds normalized arguments with the same arity and simultaneous substitution
rule; `Store::instantiate_signature` restores caller bindings even when lowering fails.

`constant_matches_inline_proof_under_simultaneous_substitution` compares a
reference at `(v, succ u)` with the explicit lambda on matching and mismatched
types. `checked_constant_order_and_stream` exercises declaration order and
invalid suffixes. `checked_constant_proposition_argument` checks the type of
the identity applied to `P → P` and rejects both ill-scoped endpoints.
`callback_error_restores_caller_scope_and_memo` checks the saved memo and
an uncached parameter after a callee fails under a nonidentity substitution.
`checked_definition_references` and `validate_constants_before_unfolding_type_aliases`
exercise mixed declarations, non-propositional signatures and type positions.

The [release suite](../scripts/check-release.sh) covers polymorphic identity
references and rejects forward, self, arity and scope errors. These are
regressions, not a proof of the declaration environment.

## Typing rules in `src/kernel.rs`

The rules below describe `check_simple`. An `Unsupported` result from
this walk or [simple definition typing](definitions.md) restarts the entire
judgment under the [scoped product rules](products.md). Neither successful
checks nor invalid judgments are retried.
For [polymorphic 3.1.0 declarations](export31.md), the simple walk's
decline is final: the retry could introduce an incompatible implicit `imax`.
The scoped retry does not reuse the prefix cache or a partial typing result.
It checks both operands before [conversion](conversion.md), including
unselected recursor minors and arguments discarded by beta reduction.
It checks applications, constant lookups and universe arguments even in
annotations, interning the name and normalized arguments. Checked sort aliases use their declared type for
inference and defer body normalization to sort exposure or comparison.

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
  domain the argument must reduce to a type variable or sort of that type,
  or a checked proposition arrow for `Sort 0`. For other domains it can be
  a term: no type in this fragment can mention that term, but removing the
  binder still changes indices.

At depth `d` under the removed binder (zero at the next domain), sorts
and indices below `d` are unchanged. Indices above `d` decrease by one.
An index equal to `d` denotes the removed variable: insert a sort unchanged,
replace `#k` arguments with `#(k + d)` to avoid capture, or lift both
endpoints for an arrow replacement. Decline
arrow replacements into vectors already containing arrows. Fail if this
needs a missing variable, a proof as a type,
or an overflowing index. A failed substitution discards the whole inference.

The release checker also tracks a body when it can perform a [head beta
step](beta.md). An application in a theorem domain or lambda annotation
must yield a type with a known body and a single sort. In a theorem
conclusion that sort must be `Sort(0)`.

When comparing vectors, `check_simple` requires structural equality,
independent of names or `ExprId`. `infer` uses frames to return from lambda
bodies and visit application operands in order. For a fully applied recursor
it can check a whole sequence of arguments at once and reuse a successful
[recursor judgment](products.md#recursor-applications) only within the same
inference and binder prefix. There is no external oracle or implicit axiom.
An expression ID alone isn't enough: expression 1 in the fixture denotes
`P` in the inner annotation but `h` in the body. The type of `h` was stored
as `Var(0)` and becomes `Var(1)` in the body.

### Paired binders

The two walks would start empty. While the next product and lambda have
the same domain ID, `check_simple` validates or reuses that domain once before extending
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

### Binder-prefix reuse

`check_export` creates one append-only chain for this stream. An eligible
prefix with two variable tails needs no `Scope`; fallback creates a fresh
one before continuing. Only the empty universe binding list is eligible,
and the only keys are literal `Sort 0` and `BVar(j)` with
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
See [measured domain checks](performance.md#why-share-work) for a comparison
with the cache disabled and the cost of reserving it.

## Machine-checked obligations

On x86-64 Linux with rustup, Rust 1.100.0, Cargo's bin directory on `PATH`,
`flock`, GNU `timeout` and network access for installation, run from the root:

```sh
bash scripts/setup-kani.sh
bash scripts/check-proof.sh
cargo test --locked lookup_lifts_dependent_binder
```

Setup and proofs share `target/kani.lock` and use `target/rustup`, leaving
the workspace toolchain alone. The harness timeouts start after lock
acquisition. [CI](../.github/workflows/ci.yml) also tests this setup with
a read-only default rustup home.

`scripts/check-proof.sh` checks the Kani version and runs harnesses sequentially with
`kani` on inductive arity, enumeration rules, context, level atoms, universe
bindings, the standalone structure model and [recursive fields](recursive.md),
and with `cargo kani` on the library including [indexed](indexed.md) checks,
two-field structures, enumeration use and shared recursor universe selection
(4 GiB virtual memory per process, GNU `timeout` at 120 s per harness).

The original [function eta](eta.md) and [projection](projections.md) models
and the [declaration safety model](safety.md) run only in tests and Kani.
So do the [natural arithmetic harnesses](nat-mul-div.md#bounded-evidence):
they assume evidence for the operation, not provided by the release checker.
The [Nat eligibility harnesses](nat-eligibility.md#evidence-and-limits) check
which definitions qualify on a supplied view of declarations. The release
checker doesn't build that view or use the result to authorize arithmetic.
The [Prop elimination](prop-elim.md) harnesses check an isolated rule, not
the release decision to allow large elimination. The recursive field checks
(`only_uniform_direct_fields`, `recursive_calls_in_field_order`)
exercise `src/export/recursive/field.rs`; `direct_call_operand` exercises
the production matcher for a recursive argument.

The [delta harness](delta.md#evidence-and-limits) checks one unfolding step
in a model, not the release conversion loop. The [quotient harnesses](quotient.md#verification)
check prerequisites and computation on supplied inputs. Neither model is
compiled into the release checker.

Kani 0.69.0 uses CBMC 6.11.0 here. Check each harness for zero failures
and its expected covers. A cover shows a case is reachable, not that a
rule is correct. A timeout leaves the harness undecided.

Expect four covers each for lookup, both prefix harnesses and
[`guarded_level_rules`](../src/level/atom.rs), six for `application_and_substitution`,
two for `checked_head_step_short`, eight each for `checked_head_step`
and its one- and two-binder variants,
three each for `exact_simultaneous_bindings` and `complete_signature`, and two each
for `counts_leading_products`, `wide_parameter_rules` and `product_universes`.
The [shared inference harnesses](products.md#proof-boundary) also check let and
projection cutoffs, conversion-dependent application, projection selection,
recursor keys and the argument stack for a fully applied recursor.
The four general [conversion harnesses](conversion.md) have twelve covers.
In the same module, `natural_successor` checks [natural literals](naturals.md#checks)
and adds five covers: one, a larger positive value, a mismatched recursor
family, zero and the 32-bit maximum.
The seven [structure harnesses](structures.md) have seventeen covers.
The four [enumeration harnesses](enumerations.md) have eleven covers.
The two [declaration safety harnesses](safety.md#evidence-and-bounds) have five covers each.
The eta and Prop elimination pairs have seven covers each. The two [projection
harnesses](projections.md) have six. The two direct recursive-field harnesses
have three covers and the operand harness has three more.
The [standalone occurrence proofs](recursive.md#implementation-proof-boundary)
have five covers between them.
The two [export profile harnesses](export31.md) have five.
The three [indexed harnesses](indexed.md) have eight covers.
The four natural arithmetic harnesses have seventeen covers.
Each of the three Nat eligibility harnesses has two covers: authorization
and denial.
The seven shared inductive harnesses have twenty covers: three for motive
universe selection, two for binder relocation, two for [prefix application
comparison](inductives.md), two for large elimination, four for
[saturated selectors](inductives.md#bounded-proofs), three for optional field annotations
and four for [singleton elimination](singletons.md).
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
component of that prefix equals the specified substitution. Each input slot
has its own `kani::any()` so the proof need not unwind array construction.
The harness scans the four possible result positions up to (but excluding)
the domain, computing depth from position and checking the lifted sum in
`u128`. The driver checks the full domain once
with MiniSat, as does `bash scripts/test-application-and-substitution.sh`
after Kani setup. The six covers
witness mismatch, overflow, simultaneous lifting under at least two binders
with lowering and preservation, sort insertion under at least two binders,
lowering for a non-variable proof and successful substitution of an arrow
below a binder.

On Linux, `bash scripts/test-application-load.sh` pins the standalone
script and two CPU competitors to one allowed CPU with `taskset`. All three
consecutive invocations must verify with zero failures and six covers
each within the original 120-second and 4-GiB limits. A timeout or missing
verdict stops the test immediately.

Separately, `bash scripts/test-application-partitions.sh` requires three
consecutive pairs at the same 120-second and 4-GiB limits, not fallback
retries. `short_application_and_substitution` unrolls lengths `0..=4` and
`full_application_and_substitution` checks length `5`. Together they exhaust
the original lengths. All three harnesses use the same assertions, arbitrary
entries, arity and replacement, and unwind bound 6. Each must satisfy all six
covers; mismatch is witnessed at length two except in the length-five partition.
The executable imposes no such length bounds.
The [head-step proof](beta.md) also checks substitution into the body.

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
natural-number `imax`. It also checks that dominance survives strengthening
the dominated atom's guard by an arbitrary third atom, the local implication
used to stop a live join. The evaluation specification uses `u64`. This does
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
mutual definitions, axioms, unsafe or partial definitions, opaque declarations,
quotients, inductives outside the [supported schemas](inductives.md), unchecked
lets and projections, unauthenticated natural literals, unchecked `optParam`
constructor annotations, other literal kinds, expression metadata and work
limits when neither head beta nor shared inference can finish. Shared conversion
does not replace exact checks on generated recursor and rule annotations.
Before declining a recognized 3.2.0 record,
the decoder checks its name, level and expression references against the
tables so far, including nested inductive declarations and recursor rules.
See [inductive structure and its bounded telescope proof](inductives.md) for
the common checks that precede the separate semantic judgment.
`bad_references` mutates these fields independently. A decline does not imply
that non-reference fields, group semantics or typing were validated. Unknown
record shapes in 3.2.0 are malformed; out-of-profile 3.1.0 tags decline.
The release checker implements a bounded subset of [definitional equality](conversion.md),
not a decision procedure for all Lean terms.

## Evidence from Arena streams

The [local replay](performance.md#local-arena-replay) measures whole-file
verdicts. To compare releases, use separately built executables as `BASE`
and `HEAD` and run `python3 scripts/check-arena.py "$ARCHIVE" "$BASE" "$HEAD"`.
The runner checks labels and transitions outside the kernel. It cannot prove
that the same rule was exercised or that a rejection was for the right reason.

For example, an earlier comparison on that same public archive, from
`a2d52e80cbe30dce4dd42e51a131f2f8afcb7b17` to
`c4f50c0840993083d150db6a1ec97fa2fe0f77a3`, moved 420 first stops from
universe levels to expressions, declarations or an axiom. None of the 493
file verdicts changed. A separate Mathlib run also reached a later obstacle
and still declined. Neither observation establishes a new derivation.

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
