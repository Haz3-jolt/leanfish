# Leanfish

If someone sends you a Lean 4 proof, how can you check it without relying
on the same software that produced it? Leanfish is an independent checker
written in Rust. It reads Lean's exported declarations and checks proof
terms against their stated types. It doesn't run tactics, call Lean or
take the exporter's word for the result.

[![Rust edition 2024](https://img.shields.io/badge/Rust-2024-b7410e)](Cargo.toml)
[![MIT license](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

## Check a proof

Take [this theorem](tests/fixtures/Identity.lean):

```lean
theorem propId (P : Prop) (h : P) : P := h
```

Pick any proposition `P`. If you give `propId` a proof `h` of `P`, it
returns that proof. It doesn't establish `P` without the hypothesis.

The repository includes the [unedited export](tests/fixtures/identity.ndjson)
from Lean 4.38.0-rc1. You don't need Lean, a solver or a benchmark download.
From the root of a fresh checkout on x86-64 Linux, use Rust 1.100.0 with
Cargo, a system linker and Cargo's default `target` directory. Cargo needs
access to the locked dependencies on the first build.

```sh
cargo build --release --locked
target/release/leanfish < tests/fixtures/identity.ndjson
echo $?
```

Cargo prints build messages. **The checker itself is silent on success.**
It reports the verdict through the process exit status, so the last command
prints `0`. The input is newline-delimited JSON, one record per line, not
Lean source. See [how the fixture was generated](tests/fixtures/README.md).

## Read the verdict

The [CLI](src/main.rs) writes diagnostics to stderr. Check both the status
and the prefix:

- **0, accepted.** At least one theorem, definition or inductive group
  checked, every record passed the applicable checks and stdin ended cleanly
  with no pending lets or projections.
- **1, `invalid:`** A rule failed, for example because the proof has the
  wrong type. A bad second proof fails the whole stream.
- **1, `malformed:`** The checker couldn't read a complete, well-formed
  input. Empty stdin, a broken reference or a read error can cause this.
- **2, `unsupported:`** The checker declined, for example on an axiom.
  Even after a valid prefix this is neither verification nor a judgment
  that the claim is false.

[Follow `propId` through the kernel](docs/walkthrough.md) to see why one
number in the export can mean either `P` or `h`. Then change one reference
and watch the checker reject the result.

## What can I rely on?

Leanfish checks a subset of export format 3.2.0 and a
[smaller 3.1.0 profile](docs/export31.md). In 3.2.0 it checks theorems and
[safe definitions](docs/definitions.md) with universe parameters, dependent
functions and local lets. A theorem must prove a proposition. A definition
can also return data.

Two types can agree without looking alike. The [conversion engine](docs/conversion.md)
can unfold an earlier checked definition, compute with a validated recursor
or select a field from a constructor. The [inductive checker](docs/inductives.md)
handles structures, enumerations and some indexed, recursive and mutual
families. Once it has checked the `Nat` group, Leanfish can read
[natural numbers](docs/naturals.md) of arbitrary precision without building
a chain of successors. When `Nat.rec` needs to inspect a positive literal,
the checker exposes one successor at a time, within its work limit. It can
also [compare closed numbers](docs/nat-ble.md) after checking that the
exported `Nat.ble` definition obeys the comparison equations. It declines
[nested recursors](docs/nested.md), [quotient declarations](docs/quotient.md)
and terms that exceed its work limits.

The goal is to prove the Rust implementation sound: every accepted stream
should have a derivation for each declaration under explicit assumptions.
So far, machine-checked proofs cover **bounded steps**, such as
[looking up a variable under binders](docs/soundness.md#lookup_selection_and_lift).
They don't establish the correctness of the
decoder, the entire kernel or the compiled executable. We still rely on
the rules matching Lean, the Rust toolchain and the runtime environment. The
[soundness notes](docs/soundness.md) spell out the rules, assumptions and
remaining gaps. End-to-end soundness and consistency are open goals.

Checking all of Mathlib efficiently is also a goal. Leanfish follows the
[Lean Kernel Arena interface](https://github.com/leanprover/lean-kernel-arena#contributing-checkers).
Local replays use a downloadable subset, not the full suite or an official score.
Getting farther into Mathlib before declining still leaves it unchecked.
See the [performance notes](docs/performance.md) and
[local benchmark guide](bench/README.md).

## Get involved

Browse the [documentation](docs/README.md) or learn how to
[report a failing example or propose a change](CONTRIBUTING.md).
Agent-authored pull requests are
welcome when agents formally verify their work. For behavior changes, link
the implementation and machine-checkable proof, state the property, bounds,
assumptions and gaps, and give the verification command and result on that
revision. Tests and timings alone aren't proofs. For documentation, cite
the proof behind correctness claims and check the examples and diagrams.
