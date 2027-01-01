# aspis-stark

aspis-stark is a general STARK verifier for Solana. STARK proofs are normally considered too large to verify on Solana in a single transaction, so the usual routes wrap each STARK in an outer proof or spread verification over many transactions; aspis-stark registers any circuit as on-chain data and verifies a proof for that circuit natively in one transaction under Solana's 1,400,000 CU limit, and the Aspis private payment verifies at 1,053,948 CU on devnet. Because the Circle STARK verifier runs directly on-chain and uses only hashes, there is no wrapping proof, no trusted setup, and no elliptic-curve assumption for a quantum computer to break, and on-chain registration enforces a 128-bit security level that is proved in Lean 4 for every accepted circuit.

| Circuit | Rows | Verify | Proof |
|---|---:|---:|---:|
| Fibonacci | 1,024 | 541,526 CU | 58.8 KB |
| Fibonacci, with witness masking | 1,024 | 606,478 CU | 60.6 KB |
| Fibonacci | 4,096 | 703,448 CU | 71.6 KB |
| Poseidon2 hash chain | 1,024 | 850,467 CU | 72.7 KB |
| Allowlist (Merkle depth 20), with witness masking | 1,024 | 939,759 CU | 61.3 KB |
| Aspis private payment | 1,024 | 1,053,948 CU | 65.4 KB |
| Solana's per-transaction limit | | 1,400,000 CU | |

The on-chain verifier checked all six circuits in confirmed transactions on Solana devnet, with addresses and signatures in [`docs/DEVNET.md`](docs/DEVNET.md). The verifier generalises the [Aspis](https://github.com/DJBarker87/aspisZK) payment verifier to any circuit over the Mersenne-31 field and shares [`solmath-fields`](https://crates.io/crates/solmath-fields) with the prover for field arithmetic and Poseidon2. You can prove on a laptop in a few seconds or in a browser through WebAssembly.

## Write a circuit

You describe a circuit in Rust, register the compiled circuit on-chain once, and any Solana program can then check proofs for your circuit.

```rust
use aspis_stark_circuit::*;

let mut c = Circuit::new(rows(256));
let (a, b) = (c.column("a"), c.column("b"));
let [p0, p1, out] = c.public_inputs();

c.on_first_row(a.eq(p0));
c.on_first_row(b.eq(p1));
c.on_transition(a.next().eq(b));
c.on_transition(b.next().eq(a + b));
c.on_last_row(b.eq(out));
```

The compiler picks the cheapest parameters that clear 128 bits, lays out the columns, and prints compute units, proof size, upload count, and single-transaction fit before you prove. When a witness is wrong, the local checker tells you the constraint name, the failing row, and the cell values. Call `c.masked(true)` to mask the witness, placing active rows in half the trace and fresh randomness in the rest.

```
cd crates/aspis-stark-circuit
cargo run --release --example circuit_demo -- fibonacci
```

## Use a ready-made circuit

Four ready-made circuits need no constraint writing. Pass a config struct to get back a compiled circuit, a prover, a local verifier, and a cost report. All four mask the witness by default.

| Circuit | Proves |
|---|---|
| `allowlist` | Allowlist membership in a Merkle tree under a public root |
| `claim` | Membership plus a one-time claim nullifier bound to an application and a recipient |
| `preimage` | Knowledge of a Poseidon2 hash preimage of a public digest |
| `range_check` | A committed value lies within public bounds |

```rust
use aspis_stark_gadgets::templates::{allowlist, AllowlistConfig, AllowlistPublic, AllowlistWitness};

let tpl = allowlist(AllowlistConfig::default())?;
let proof = tpl.prove(&AllowlistPublic { root }, &AllowlistWitness { secret, index, siblings })?;
assert!(tpl.verify(&AllowlistPublic { root }, &proof.bytes));
```

The gadgets behind the four circuits (Poseidon2, Merkle paths, range checks, booleans, and selects) live in `crates/aspis-stark-gadgets`, and you can combine the same gadgets to build larger circuits up to the full Aspis payment statement.

## Check a proof from a program or a web page

Your Solana program checks a proof with one cross-program call through `aspis-stark-cpi`. The helper calls the verifier and checks the authenticated return data for your circuit identifier and public inputs.

```rust
let public_hash = aspis_stark_cpi::invoke_verify(verifier, air, proof, &expected_air_id, &public_inputs)?;
```

From a web page, `@aspis/stark` proves in WebAssembly, uploads chunks in parallel, checks the proof on-chain, and closes the staging account to refund rent.

```ts
const aspis = createAspisStark({ rpc, cluster: "devnet" });
const result = await aspis.proveAndVerify({ circuit, inputs: trace, publicInputs, signer });
```

Your user approves one wallet transaction, and on devnet `proveAndVerify` finishes in about four seconds from the first upload chunk to confirmed verification. [`js/aspis-stark/README.md`](js/aspis-stark/README.md) covers the browser and Node package.

## Security

On-chain registration checks in exact integer arithmetic that a circuit clears 128 bits of soundness per proof, without grinding, and refuses any circuit that breaks the registration rules. [`docs/DEVNET.md`](docs/DEVNET.md) records four devnet transactions where the on-chain program refused invalid circuit descriptions.

`proofs/v2/starkgen` proves the registration soundness bound in Lean 4. For every circuit description that passes the registration checks, a prover without a valid witness is accepted with probability at most 2^-128 (theorem `StarkGen.Bytecode.registered_concrete`). The theorem covers format versions 1 and 2, circuits with and without copy links, and circuits with optional witness masking. For the Aspis payment circuit, the bound is below 0.701 × 2^-133 (`payment_concrete`). The statement is about the Lean model of the verifier and its registration checks, and the Lean model follows the Rust verifier and registration code function by function.

The proximity step uses [ArkLib](https://github.com/Verified-zkEVM/ArkLib)'s Lean formalisation of Theorem 4.6 of Ben-Sasson, Carmon, Haböck, Kopparty and Saraf (2025). Theorem 4.6 is ArkLib's work, used here with thanks.

`crates/aspis-stark/ZK-DESIGN.md` describes the witness-masking construction in format version 2, and `StarkGen/Zk` proves the core masking statement in Lean 4 for fixed verifier challenges.

## Repository layout

| Path | Contents |
|---|---|
| `crates/aspis-stark` | Circle STARK verifier core for sumcheck and circle-code opening over Mersenne-31 (`no_std`, no unsafe code). |
| `crates/aspis-stark-air` | Circuit description format, static validator, registration checks, constraint interpreter, and `AIR-FORMAT.md`. |
| `crates/aspis-stark-circuit` | Rust circuit builder, compiler, local witness checker, and cost report. |
| `crates/aspis-stark-gadgets` | Reusable circuit gadgets and the four ready-made circuits. |
| `crates/aspis-stark-prover` | Prover library and command-line tool for any registered circuit. |
| `crates/aspis-stark-explain` | Tells you stage by stage why a proof was rejected or a circuit was refused. |
| `crates/aspis-stark-p3` | Runs small Plonky3 `Air` definitions over Mersenne-31 through `aspis-stark-circuit`. |
| `crates/aspis-stark-client`, `crates/aspis-stark-cpi` | Blocking Rust client, command-line tool, and cross-program invocation helper for Solana programs. |
| `crates/aspis-stark-wasm`, `js/aspis-stark` | WebAssembly browser prover and `@aspis/stark` TypeScript package. |
| `programs/` | On-chain Solana verifier program, example calling program, and proof staging program. |
| `proofs/v2/starkgen` | Lean 4 soundness proof, theorem statements, and `#print axioms` records (`STARKGEN.md`, `StarkGen/Bytecode/NOTES.md`). |

## Tests

```
cargo test --workspace --release --all-features --exclude aspis-stark-client
```

The client end-to-end tests run against the compiled Solana programs. Build the programs on Linux with `programs/aspis-stark-verifier/build-sbf.sh` (Solana platform-tools v1.57), point `STARK_ELF_DIR` at the output, and run `cargo test -p aspis-stark-client --release`.

Check the Lean 4 proofs with `proofs/v2/starkgen/check.sh` against `proofs/v2/lean436` in the Aspis repository.

## Licence

MIT or Apache-2.0, at your option.
