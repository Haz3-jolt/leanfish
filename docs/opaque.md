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
parameters and type; `body` is `None` for opaque declarations, theorems and
inductive members, `Some(value)` for ordinary definitions even with hint
`opaque`. An opaque body may use a checked eliminator but the signature
receives neither inductive metadata nor a recursor. Even when `Switch.on`
selects the second minor, the first minor must have the expected type.

The raw opaque value remains syntax in the arena. In [shared conversion](conversion.md),
`Store::constant` represents its name and normalized universe instance as a
`Node::Const`, never an alias or unfoldable definition. After `opaque Hidden :
Type := Prop`, `Hidden → Hidden` differs from `Hidden → Prop`. The scoped type
test also distinguishes two universe instances of the same opaque type even
when its value ignores that universe. An ordinary definition wrapping an
opaque application can unfold, but conversion still compares both arguments
of the opaque head, not just those used in its implementation.

`Signature::sort_identity_domain` needs the published definition body. In
`structures::general_structures`, changing `markType` to an opaque with the
same lambda leaves `Mixer` unsupported (`product requires conversion`) and
unpublished. Lean rejects this mutation (`type expected`); the decline is not
a checked rejection.

## Evidence and bounds

`bash scripts/check-proof.sh` runs `kernel::opaque::admission` on the production
admission step in [`src/kernel/opaque.rs`](../src/kernel/opaque.rs).
With two symbolic prior names, arbitrary declaration and
expression IDs, zero or one parameter and either opaque or definition dispatch,
it checks that a duplicate cannot reach validation. Otherwise the callback
receives the unchanged roots, scope and rule. Invalid and unsupported results
propagate; success preserves the name and signature, installs no inductive or recursor metadata and
exposes a body only for a definition. Unwind 32 includes diagnostic string
comparisons. The six covers exercise a duplicate, both errors, both opaque
arities and a definition.

The callback models the typing outcome. This does not prove the decoder,
HashMap, inference traversal, actual insertion or EOF handling. The existing
`complete_signature` proof compares up to five components per vector;
`application_and_substitution` checks up to five function and two argument
components, including rejection of mismatched arguments. The [scoped
application proof](products.md) checks that a failed domain comparison
cannot extend a one-argument prefix. It models the conversion result, not
the whole conversion algorithm. These are proof bounds, not input limits.

Use Lean 4.38.0-rc1 (`4b0b4e960f459d46bcc702df65fcda065cba602f`) with the
bundled `leanexport` and `leanchecker-paranoid` on `PATH`:

```sh
cargo build --release --locked
binary=${CARGO_TARGET_DIR:-target}/release/leanfish
bash scripts/check-release.sh "$binary"
python3 scripts/check-opaque.py "$binary"
```

The runner exports five controls from `tests/fixtures/Opaque.lean`, then
replays each export and a mutation through Lean's kernel and the release CLI.
Both accept `Hidden`, `useLeft`, `same`, `wrappedSame` and `atProp`. Both reject
respectively a self-reference, the ill-typed second argument, changing just the
codomain to `Prop`, changing the conclusion from `wrapped P P` to `wrapped P Q`,
and dropping a universe argument. The Lean diagnostics must identify
the corresponding kernel errors; leanfish must report `invalid:` rather than
malformed input or a decline. Neither verdict is input to the other checker.

## Frozen cb9adefe replay

For each member of `/opt/lean-factory/arena/cb9adefe/lean-arena-tests.tar.gz`,
extract with `tar -xOzf "$archive" "$member" > target/case.ndjson`, then run
`"$binary" < target/case.ndjson` and `leanchecker-paranoid --from-export target/case.ndjson`.

| Member | Lean (exit 1) | leanfish |
| --- | --- | --- |
| `bad/tutorial/014_selfProof.ndjson` | unknown constant `selfProof` | 1, invalid: unknown constant (theorem, not opaque) |
| `bad/other/opaque-unread-arg.ndjson` | type mismatch in `bad`, `o 1 2` vs `o 1 3` | 1, invalid: product type mismatch (line 123) |
| `bad/other/opaque-unread-arg-def.ndjson` | type mismatch in `bad_def`, `f x y` vs `f x z` | 1, invalid: product type mismatch (line 136) |

The pinned base declines both opaque records at line 107. With opaque checking
and [checked Nat literals](naturals.md), the prefixes through line 122 in the
literal case and line 135 in the wrapper case pass. Only the final theorems
fail: the second arguments differ even though `o` ignores them.

Local locked `scripts/check-arena.py` replay, **not independent evidence**:

| Revision | Valid accepted | Invalid rejected | Declined |
| --- | ---: | ---: | ---: |
| Base `2652890f749a6e7f79c2d39d08a896d6417c9fa4` | 172/258 | 157/235 | 164 |
| Provider merge `b91d48d8a9760a2978332dec8965753596e185d9` | 172/258 | 159/235 | 162 |

All 329 decisions survived. Only the two opaque rejections above changed
from declines to decisions. There were no losses, wrong decisions or execution
errors on these 493 inputs. The prefixes do not count as gains. Nine omitted
cases and full Mathlib were not measured locally.

## Independent replay

In a clean checkout of the published C-45 head with both histories fetched,
pin the revisions once. Check live branch tips, not just cached tracking refs.
The ancestry check excludes divergent tips even when all decisions survive.

```bash
set -euo pipefail
remote_tip() { git ls-remote --exit-code --refs origin "refs/heads/$1" | cut -f1; }
published_head() { factory change status C-45 | jq -er .head_sha; }
base_sha=$(remote_tip main)
head_sha=$(published_head)
readonly base_sha head_sha
verify_pair() {
    test "$base_sha" = "$(remote_tip main)" &&
    test "$head_sha" = "$(remote_tip factory/lean-43)" &&
    test "$head_sha" = "$(published_head)" &&
    test "$head_sha" = "$(git rev-parse HEAD)" &&
    git diff --quiet HEAD -- &&
    git merge-base --is-ancestor "$base_sha" "$head_sha"
}
verify_pair
printf 'base=%s head=%s\n' "$base_sha" "$head_sha"
```

Build both clean revisions with `cargo build --locked --release`. Run
`python3 scripts/check-arena.py "$archive" "$base_binary" "$head_binary"`
and replay full Mathlib separately on stdin with each binary. Run `verify_pair`
again in the **same shell** after both suites, without resetting the pins.
On mismatch, discard the comparison, refresh through Factory and remeasure.
Record both SHAs, gains, declines, losses, wrong decisions and errors for each
suite on LEAN-43. Require zero losses, wrong decisions and errors, green CI
including both complete Kani suites, and independent review of that same head.
