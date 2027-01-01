# Scoped product domains (LEAN-22)

When the [format profile](export31.md) permits it, `check_declaration` restarts
both walks on `product::DOMAIN` or a later `Unsupported` after a product binder.
`arrow_binder_then_quantified_argument` exercises a `P → P` binder followed
by an ignored quantified argument: the argument still has to be a proposition,
not a product ending in a proof. The retry in `src/kernel/product.rs` starts
with an empty context and fresh level scope. A product type cannot fit a
single `BinderType::Var` or `Sort`. Instead, intern syntax with normalized
sort IDs per declaration. Equal IDs mean identical syntax modulo binder
names, binder info and level normalization. They **never** cache typing:
infer both uses of an open expression in their own contexts.
The fallback shares only the earlier verified declarations with the simple
walk. On a constant, `with_constant` checks lookup, arity and caller scope;
even a valid reference then declines because `Node` cannot represent it.
`product_fallback_checks_constant_arguments` exercises this boundary.

* Infer `Sort u : Sort (succ u)`. Look up `#i` in the prefix before its
  binder, lifting the stored type by `i + 1` when using it here.
* For `∀ x : A, B`, require `A : Sort u` before extending by **A**, not
  by `Sort u`. Require `B : Sort v` in that extended context. Pop the
  binder and use `Scope::product_sort(&[u], v)` for `Sort (imax u v)`.
  For a lambda with the same domain, infer the body type in that context
  and build the corresponding product. No proposition shortcut skips a
  domain, even when `v = 0`.
* For `f a`, require a product type of `f` and exact equality of the
  inferred argument type and domain. Substitute **a**, not its type, in
  the codomain. At cutoff `d`, keep smaller indices, replace `#d` by
  `a` lifted by `d`, and lower larger indices by one. Lifting shifts only
  indices at or above the cutoff. Only a binder body increases the cutoff.
* Require the declared type to inhabit a sort, specifically `Prop` for a
  theorem. For both theorems and safe definitions, compare its whole syntax
  with the inferred type of the value. A mismatch at an
  application may require conversion, so decline it. There is no rule for
  proof irrelevance, eta, beta reduction or constant unfolding here. Exceeding
  128 recursive steps per descent or 100,000 combined inference and rewrite
  visits per declaration also declines. The level budget applies separately.

Each interned node stores the largest loose de Bruijn index plus one, or
zero for closed syntax. Applications take the maximum of the child bounds.
Products and lambdas first subtract one (floor zero) from the body's bound,
not the domain's. Byte value 255 means unknown and stays unknown under
binders. After charging the visit, skip a zero lift or an edit whose known
bound is at most the cutoff.

Only successful edits of compound roots at cutoff zero and full rewrite
fuel are memoized. The key is the node ID and either the lift amount or
the substitution argument ID, distinguished by the edit tag. All IDs and
entries belong to one checker. Rewriting is a function of syntax, not the
types of the free variables. A hit still consumes a visit and cannot skip
lookup, inference or argument checks. Recursive edits (including the lift
of a replacement) have less fuel and cannot use the table. Each insertion
requires a charged miss, so the same work budget bounds table growth.

## Proof boundary

`scripts/check-proof.sh` runs these Kani harnesses on the production steps:

* `scoped_lookup`: every index in every prefix of eight arbitrary IDs,
  including overflow, yields precisely the selected ID and required lift
  or an error.
* `formation`: arbitrary domain and body types must both be sorts; using a
  numeric `imax` callback yields zero exactly for a zero body. The shared
  LEAN-14 `level::product_universes` checks the fold up to four domains over
  three numeric levels. Actual sort IDs are **not** numbers to maximize:
  production uses the guarded level join, not the proof callback.
* `application`: arbitrary inputs select the codomain and substitution of
  the supplied term exactly for a product and matching domain ID.
* `binder_cutoffs` checks child selection, binder depth and reconstruction
  for arbitrary children and all reachable cutoffs. `variable_edits` checks
  the index laws, overflow and replacement callback arguments for arbitrary
  machine indices.
* `unaffected_edits` checks the skip decision against variable editing and
  child cutoffs for arbitrary nodes and child bounds, including sharing and
  saturation, at cutoffs 0–254. It assumes the bound table follows node IDs.
* `root_rewrite_keys` checks that matching an arbitrary stored key requires
  exactly the full-fuel root, node, operation and operand. It does not prove
  the hash table implementation or the recursive result being stored.

These are local implications, not an induction over the recursive walks.
They assume correct subjudgments, interning, scoped sort IDs, callback
implementations and context construction. They do not verify the whole
normalizer, recursion, parser, dispatch, final comparison or executable.

## Verification and integration

AC-1: Accept nested and dependent products; reject escaped variables,
non-sort components, wrong arguments, wrong universes and forward references.
Test: `cargo test --locked --test cli products::`

AC-2: With Lean v4.38.0-rc1 (`lean`, `leanexport`, `leanchecker`) on `PATH`,
compare independent theorems, the definition `keepPredicate` and malformed
and ill-typed mutations via
`leanchecker --from-export` and release stdin. `proofConversion` is a valid
Lean input deliberately declined, not a checked result. The external tools
are test-only. Test: `cargo build --locked --release && bash scripts/check-products.sh && bash scripts/check-proof.sh`

`safe_product_definition` exercises the LEAN-14 dispatch boundary: the identity
on `Prop → Prop` checks as a definition, not as a theorem. Changing its result
to `Prop` is invalid; a forward value reference is malformed and partial
definitions still decline. Both walks share `Scope::product_sort`.

Local locked release replay against `f12a9b2ba103` on the 493 public cases:
`029_defEqLambda` now checks and `bad/bugs/open-term-cache-context` is
rejected, both matching Lean. No wrong or lost decisions or errors occurred.
Four other changes are **only** later declines: `106_proofIrrelevanceUnderBinder`
requires conversion and `030`–`032` reach unsupported expressions.

AC-3: Require independent
paired cb9adefe and full Mathlib replay on the integrated revision, no wrong
or lost decisions or errors, CI and review before claiming gains. The local
493-case script does not include Mathlib. Test: `python3 scripts/check-arena.py "$archive" "$base" "$head"` and Factory paired Mathlib replay

## Scoped edit replay (LEAN-67)

AC-1: Charge hits and skips, keep depth and work guards, and isolate edits
by operand and cutoff. Test: `cargo test --locked kernel::product::tests` and `bash scripts/check-proof.sh`

AC-2: Repeating the same application costs 14 visits on `eef7546`, 10 cold
and 6 warm here. Changing the argument's binding or dropping the function
must still fail. A repeated closed codomain now fits the budget, without
accepting a wrong or unbound argument. Test: `cargo test --locked repeated_`

Local locked release comparison on all 493 cb9adefe cases: no verdict
changes against `eef7546` (64 accepted, 41 invalid, 28 malformed), or in
a separate scratch pair on `a990e938` (164 accepted, 114 invalid, 29
malformed). The rest stayed unsupported. Neither is a full Mathlib result.

For each prefix of the same VM export (6,678, 8,332 and 11,086 records),
feed its path to `cargo test --release --locked --lib structures::frozen_progress -- --ignored --exact --nocapture`.
Unassisted `a990e938` stops at record 352 (`natVal`, unsupported expression)
in both runs, with 25 verified and 511 visits across five product checks.
This checkout lacks literal, nested and general conversion support too.

To measure later declarations in isolation, run the integrated product and
level code on the trial's checked prefixes before each trial product check,
adapting literal leaves and predecessor exposure and keeping pending marks
private. The observer does not decide publication. Separately replay
`ce6c864f` itself. Both references already skip closed syntax and reuse
lowered instances. Add zero-lift skipping where absent and cache successful
root edits only (the integrated walk uses an explicit stack). Counts are
`100000 - remaining` for that declaration, not instruction counts.

| Record | Integrated observer, before → after | Trial, before → after |
| --- | ---: | ---: |
| 6678 `Nat.succ_sub_succ_eq_sub` | 33,932 → 17,529 | 37,472 → 21,845 |
| 8332 `Nat.modCore_lt` | 48,343 → 33,689 | 96,981 → 48,545 |
| 11086 `isValidChar_UInt32` | 4,856 → 4,459 | 100,000 → 100,000 |

Both checkers rejected three independently forged prefixes with `invalid:
product type mismatch` before and after. In order, replace expression 5284's
application argument with 180, expression 6660's let body with 180, or
expression 8852's lambda body with 2. The observer spent 33,880 → 17,477,
43,623 → 30,771 and 58 → 58 visits respectively.

**Remaining stop:** Both shorter prefixes pass with trial support. At
11086 the integrated observer hits the WHNF depth guard in both runs;
the trial first declines there on work after 413 verified declarations.
At entry to WHNF loop iteration 4,000 across that trial declaration, both
runs have the same term ID and 22,216 nodes. Work falls from 82,172 to
73,484 (47,033 → 38,345 rewrite visits, 307 hits). Spine and reapplication
still cost 12,361 and 8,441 visits. The comparison unfolds predecessors of
4,294,967,296 and 55,296 one at a time. Distinct operands keep generating
new edits; no arithmetic shortcut or budget change is part of this work.
