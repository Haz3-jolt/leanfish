# leanfish

Build an independent proof checker for Lean 4 and compete in the [Lean Kernel Arena](https://arena.lean-lang.org/).

## First working fragment

`leanfish` reads Lean NDJSON **3.2.0** and a [restricted 3.1.0 profile](docs/export31.md)
from stdin. It checks
theorems over propositions, including `theorem propId (P : Prop) (h : P) : P := h`.
It supports universe-polymorphic theorems with `Sort` levels built from
zero, parameters, successor, `max` and `imax`, dependent products including
[scoped product domains](docs/products.md), annotated lambdas, bound variables
and dependent applications, including applications in types. The shared
[inference path](docs/products.md) also checks ordinary lets and infers
[projections](docs/projections.md) from verified structure signatures.
Theorem conclusions must be propositions. [Standalone definitions](docs/definitions.md)
can also have non-propositional types, for example `def propAtType : Type := Prop`.
In 3.2.0 both inference paths can reference earlier checked theorems and safe definitions
at exactly their declared universe arity. It also checks [field-bearing structures](docs/structures.md),
[empty types and enumerations](docs/enumerations.md) and
[indexed reflexivity families](docs/indexed.md). Recursor use is restricted
to the unary structure, enumeration and reflexivity fragments.
For [closed zero-field singletons](docs/singletons.md) and a bounded fragment
of [directly recursive families](docs/recursive.md),
it checks recursor signatures and computation rules without executing them.
Other indexed families, nested and mutual groups, general unfolding and
full Mathlib remain unsupported. The shared comparison currently handles
normalized syntax, products, lets, bare checked definitions and applied
single-argument sort identities.

From the repository root on x86-64 Linux, use Rust 1.100.0 with Cargo,
rustfmt and Clippy, Bash and the default Cargo target directory:

```sh
cargo build --release --locked
target/release/leanfish < tests/fixtures/identity.ndjson
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked
bash scripts/check-release.sh target/release/leanfish
```

Exit 0 is silent and requires at least one checked theorem, definition or inductive group,
validation of every record and clean EOF. Exit 1
reports `malformed:` (including read failures) or `invalid:` on stderr.
Exit 2 reports `unsupported:`. The release script repeats the stdin integration
suite against the supplied executable with its environment cleared and `PATH`
empty. No Lean installation, solver or external verdict is used by the checker.
See [fixture provenance](tests/fixtures/README.md) for optional regeneration.

The machine-checked results cover **bounded context lookup, lifting, argument
type comparison, codomain substitution, universe argument pairing, guarded
level operations, definition signature comparison, product formation steps,
product universe folding, selected structure and enumeration rules, singleton
elimination flags, motive universe selection and indexed reflexivity schema steps**.
For the separate proof check,
with rustup, `flock`, GNU `timeout` and Cargo's bin directory on `PATH`:

```sh
bash scripts/setup-kani.sh
bash scripts/check-proof.sh
```

Setup installs Kani 0.69.0 in `target/kani` and its Rust toolchain in
`target/rustup`. Setup and proof scripts share `target/kani.lock` so waiting
for another run does not count against a harness's 120-second limit.
Ordinary Cargo commands keep using your existing toolchain.

See [the acceptance and proof boundary](docs/soundness.md) for the exact
rules, assumptions, unsupported features and release application tests.

## Engineering objective

Read a Lean export and check its declarations independently. Reject invalid proofs, accept valid proofs and check Mathlib with as little CPU time and memory as practical. Report unsupported inputs separately. A fast rejection of a valid proof is a correctness failure.

## Implementation language

Implement the checker in Rust. Choose data structures and optimizations whose behavior we can specify and prove. Keep the proof tied to the implementation that runs in the Arena.

## Formal verification objective

Prove soundness of the optimized checker itself. For every input the implementation accepts, establish that its declarations satisfy the specified typing rules under the declared assumptions. Connect those rules to a consistency result and explicitly account for additional axioms. Every path to acceptance belongs in the proof, including cache reuse and specialized reductions.

Track the scope of each theorem from the internal representation through parsing and the release executable. Document any trusted components and any gap between the code proved and the code shipped. End-to-end soundness remains unproved.

## Evidence for a release

- Pin the checker revision, the Arena revision and the Lean export format so another team can reproduce the run.
- Report invalid proofs accepted, valid proofs rejected, declines, crashes and timeouts separately. Include the full suite and Mathlib. The downloadable test sample omits large files.
- Exercise the rules with additional proofs and deliberately invalid variants. Keep a regression case for each discrepancy.
- Record Mathlib instruction count, peak memory and elapsed time. Compare results within the same round and distinguish local measurements from official results.

Use the [Arena checker interface](https://github.com/leanprover/lean-kernel-arena#contributing-checkers). The checker receives the export through standard input. Use exit code 0 for acceptance, 1 for rejection and 2 for a deliberate decline. Keep the verdict independent of test names, expected outputs and benchmark-specific shortcuts.

Passing tests alone does not establish formal consistency. Any claim of verification must link to a proof and state exactly what it covers.

## License

Leanfish is available under the [MIT License](LICENSE).
