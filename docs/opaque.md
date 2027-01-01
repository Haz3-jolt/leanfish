# Safe opaque declarations (LEAN-43)

## Checking and visibility

For format 3.2.0, `opaque` requires exactly `name`, `levelParams`, `type`,
`value`, `all` and boolean `isUnsafe`. `Decoder::single` resolves the references
and checks canonical singleton membership. Unsafe and mutual declarations
decline. No unchecked witness, axiom or implicit prelude is available.

`Judgment::Opaque` uses the same formation, complete body inference and
signature comparison as a [safe definition](definitions.md), including the
same scoped product fallback. The prior environment is borrowed immutably;
the candidate is absent while checking **both** roots. An application checks
its argument against the domain before substitution, even if nothing in the
codomain refers to it. For `keepLeft (P Q : Prop) := P`, `keepLeft P P` is
well typed but `keepLeft P Prop` supplies a `Type` where `Prop` is required.

Only success returns a `Signature` to the stream loop. It contains the name,
parameters and type; `definition` is `None` for opaque declarations, theorems
and inductive members, `Some(value)` for ordinary definitions even with hint
`opaque`. As for definitions, the checker supports restricted [indexed
computation](indexed.md), [enumeration forwarding and reduction](enumerations.md#downstream-use)
and [structure elimination](structures.md). None makes the opaque declaration
itself a recursor. Even when `Switch.on` selects the second minor, the first
minor must have the expected type.
The raw opaque value remains syntax in the arena, not a body available by constant
lookup. The structure parameter check recognizes an identity lambda only via
`Signature.definition`. In `structures::general_groups`, changing `markType`
from a definition to an opaque with the same lambda leaves `Mixer` unsupported
and unpublished. Lean rejects this mutation (`type expected`); the decline is
not a checked rejection. There is no general delta reduction.

After exact arity and scope checks, only a monomorphic opaque declaration
whose signature is a sort denotes a rigid type. `Signature::is_opaque` comes
from the checked judgment, not from the absence of a body: a direct recursive
family such as `Tally : Type` also has no body, but its use as a type still declines.
`Rigid` compares canonical names and is unchanged under lifting and substitution.
Thus `Hidden → Hidden` differs from `Hidden → Prop` even after
`opaque Hidden : Type := Prop`. Distinct opaque names with identical values
also differ. Polymorphic opaque **terms** can be instantiated, but polymorphic
type heads, transparent aliases, constant proposition goals, applications in
types and constants in the scoped product fallback remain unsupported.

## Evidence and bounds

`bash scripts/check-proof.sh` runs `kernel::opaque::admission` on the production
admission step. With two symbolic prior names, arbitrary declaration and
expression IDs, zero or one parameter and either opaque or definition dispatch,
it checks that a duplicate cannot reach validation. Otherwise the callback
receives the unchanged roots, scope and rule. Invalid and unsupported results
propagate; success preserves the name and signature, installs no recursor and
exposes a body only for a definition. Unwind 32 includes diagnostic string
comparisons. The six covers exercise a duplicate, both errors, both opaque
arities and a definition.

The callback models the typing outcome. This does not prove the decoder,
HashMap, inference traversal, actual insertion or EOF handling. The existing
`complete_signature` proof compares up to five components per vector;
`application_and_substitution` checks up to five function and two argument
components, including rejection of mismatched arguments. Both now quantify
over rigid components too. These are proof bounds, not input limits.

Use Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`) with the
bundled `leanexport` and `leanchecker-paranoid` on `PATH`:

```sh
cargo build --release --locked
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
bash scripts/check-release.sh "$binary"
python3 scripts/check-opaque.py "$binary"
```

The runner exports four controls from `tests/fixtures/Opaque.lean`, then
replays each export and a mutation through Lean's kernel and the release CLI.
Both accept `Hidden`, `useLeft`, `same` and `atProp`. Both reject respectively
a self-reference, the ill-typed second argument, changing just the codomain
to `Prop`, and dropping a universe argument. The Lean diagnostics must identify
the corresponding kernel errors; leanfish must report `invalid:` rather than
malformed input or a decline. Neither verdict is input to the other checker.

## Frozen cb9adefe replay

For each member of `/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz`,
extract with `tar -xOzf "$archive" "$member" > target/case.ndjson`, then run
`"$binary" < target/case.ndjson` and `leanchecker-paranoid --from-export target/case.ndjson`.

| Member | Lean (exit 1) | leanfish |
| --- | --- | --- |
| `bad/tutorial/014_selfProof.ndjson` | unknown constant `selfProof` | 1, invalid: unknown constant (theorem, not opaque) |
| `bad/other/opaque-unread-arg.ndjson` | type mismatch in `bad`, `o 1 2` vs `o 1 3` | 2, unsupported: constant in a type (`Nat` in `o`, line 107) |
| `bad/other/opaque-unread-arg-def.ndjson` | type mismatch in `bad_def`, `f x y` vs `f x z` | 2, unsupported: constant in a type (`Nat` in `o`, line 107) |

Both unread cases compare well-typed applications with different arguments;
both prefixes through line 106, including `Eq` and `Nat`, check. The pinned
base declines the opaque record; the merge reaches its signature but cannot
use a recursive family as a rigid opaque type. Neither reaches the theorem.
The local `scripts/check-arena.py` comparison against
`eef75463ee4932f5950d07bb4b23786732f87c82` preserves all decisions:
64/258 valid accepted, 69/235 invalid inputs rejected (41 invalid, 28 malformed),
360 declined. Only the two unread cases change decline reason. Zero gains,
losses, wrong decisions or errors on these 493 inputs. The 11 acceptances and
one rejection recovered relative to `838ea1d63c0e` were already checked by
the pinned base. This is internal rule progress, not an independent result.
Nine omitted cases are unmeasured.
Require separate revision-pinned operator comparisons on the published integrated
revision for cb9adefe and full Mathlib, plus CI and independent review.
