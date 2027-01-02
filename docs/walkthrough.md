# How Leanfish checks `propId`

The [proof you just checked](../README.md#check-a-proof) has a puzzle in
its [export](../tests/fixtures/identity.ndjson). The same expression stands
for two different things, even in this [one-line theorem](../tests/fixtures/Identity.lean):

```lean
theorem propId (P : Prop) (h : P) : P := h
```

## One stream, one verdict

[The CLI](../src/main.rs) locks stdin and passes it to
[`check_export`](../src/lib.rs). Its `check_records` loop reads one record at
a time. A checked declaration can become available to later records, but
the checker can't accept until it reaches the end of the stream.

```mermaid
flowchart TD
    input[Standard input] --> run[Decode records and validate declarations]
    run -->|First error| err{Unsupported?}
    run -->|Clean EOF| any{Checked any declarations?}
    err -->|Yes| stop[2 declined]
    err -->|No| bad[1 malformed or invalid]
    any -->|No| bad
    any -->|Yes| ok[0 accepted]
```

Metadata, names, levels and expressions don't count as declarations. Errors
stop the loop immediately. A read failure is malformed input, not EOF.
“Clean EOF” includes a final [pending check](../src/term.rs): an unchecked
let or projection means exit 2 even if earlier declarations passed.
For exit 1, stderr distinguishes malformed input from a failed rule.

## Read the export backwards

The last record tells us what needs checking:

```json
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}
```

Name 1 is `propId`. Expression 4 is its claim, and expression 6 is the
proposed proof. Names (`in`) and expressions (`ie`) have separate numbering.
[`Decoder::next_record`](../src/export.rs) has already read the 3.2.0 header
and built these nodes in the [`Arena`](../src/term.rs):

- Expression 0 is `Sort 0`, Lean's `Prop`. Expressions 1 and 2 are `bvar 0`
  and `bvar 1`. These count binders outward, starting at the nearest binder.
- Expression 4 binds `P` with domain 0. Its body, expression 3, binds `h`
  with domain 1 and has body 2. Together these `forallE` nodes say
  `∀ (P : Prop), P → P`.
- Expression 6 binds `P` with domain 0. Its body, expression 5, binds `h`
  with domain 1 and returns expression 1. These `lam` nodes say
  `fun (P : Prop) (h : P) => h`.

The arena requires consecutive expression IDs and resolves references to
earlier nodes. Keeping a shared node instead of expanding each use saves
copies. Streaming still costs memory: later records can refer back to syntax
and to checked signatures. And a node ID alone cannot tell us its type.

## Match the binders

After a duplicate-name check, `check_records` calls
[`check_declaration`](../src/kernel.rs) with the theorem judgment. Its
`check_simple` pairs each `Pi` (the kernel's `forallE`) with a `Lam` while
their domain IDs match. This saves checking the same domain twice. A
different ID ends the shortcut, not the proof: the checker can still compare
the remaining goal with the inferred proof type.

1. Pair 4 with 6. Domain 0 introduces `P : Prop`. The first context entry
   is `Sort(0)`.
2. Pair 3 with 5. In the annotation of `h`, **expression 1 means `P`**:
   only `P` is in scope. The kernel checks that it denotes a type and
   records `Var(0)` as the type of `h`, relative to that earlier context.
3. Inside the body, **expression 1 means `h`**. The goal is expression 2,
   one binder farther out: `P`.

For this theorem without universe parameters, `PrefixCache` holds both
checked entries. It keeps a single bounded prefix per export, not a map of
successful proofs. A later theorem can reuse matching entries in order.
On divergence or when the cache fills, the checker copies the matched part
into a local context and continues there. This trades extra storage and
occasional copying for less work on repeated binders.

## Is the last variable a proof of the goal?

Both remaining nodes are variables, so `check_simple` borrows the checked
prefix and calls [`check_variable_tail`](../src/kernel.rs). The goal must
be a proposition **and** the proof must have that proposition as its type.
Here the goal index is 1, so the expected type is `Var(1)`.

```mermaid
flowchart TD
    goal{"Goal has type Prop?"} -->|Yes| proof{"Proof has type P?"}
    goal -->|No| reject[Invalid goal]
    proof -->|Yes: return h| pass[Theorem checks]
    proof -->|No: return P| fail[Proof type mismatch]
```

[`lookup`](../src/context.rs) counts back from the end of the context and
shifts stored variable indices by the number of binders crossed, including
the selected binder. Looking up goal 1 gives `Sort(0)`. Looking up proof 0
selects `h` and shifts its stored `Var(0)` to `Var(1)`. It still points to
`P`, exactly the required type.

Try returning `P` itself instead. Change only the body of expression 5 to
expression 2, leaving the annotation alone:

```sh
sed '/"ie":5/s/"body":1/"body":2/' tests/fixtures/identity.ndjson | target/release/leanfish
echo $?
```

Now the proof lookup gives `Sort(0)`, not `Var(1)`. A proposition is not
its own proof. Expect `invalid: proof type mismatch` on stderr and status 1.
For the original, `check_records` inserts the checked signature under name 1.
It then sees clean EOF with a nonempty environment, and `main` returns 0
without printing anything.

## What did we establish?

The example exercises a real path. It doesn't prove that path correct for
all inputs. The Kani harnesses [`lookup_selection_and_lift`](../src/context.rs)
and [`borrowed_tail_checks_both_variables`](../src/kernel.rs) check the lookup and decision rules
for contexts of up to eight entries with arbitrary indices. They take the
context as input; neither proves that decoding and traversal built the right
one. See [assumptions and bounds](soundness.md#machine-checked-obligations),
[performance tradeoffs](performance.md) and the [guide index](README.md).
