# aspis-stark

STARK proofs verified natively on Solana, for your own circuit, in one transaction. No trusted setup, no wrapping proof, and a 128-bit security level that registration enforces.

You describe a circuit in a few lines of Rust, register it on-chain once, and any program can then require a proof with one cross-program call. The verifier is the one that settles [Aspis](https://github.com/DJBarker87/aspisZK) private payments, generalised from one circuit to any. Field arithmetic and Poseidon2 come from the published [`solmath-fields`](https://crates.io/crates/solmath-fields) crate.

## Measured on chain

| Circuit | Rows | Verify | Proof |
|---|---:|---:|---:|
| Fibonacci | 1,024 | 545,013 CU | 58.8 KB |
| Fibonacci | 4,096 | 703,037 CU | 71.6 KB |
| Poseidon2 hash chain | 1,024 | 847,798 CU | 72.7 KB |
| Aspis private payment | 1,024 | 1,050,600 CU | 65.4 KB |
| Solana's per-transaction limit | | 1,400,000 CU | |

The first three rows are transactions on Solana devnet. The payment row is the same verifier program in the LiteSVM test harness. Proving takes a few seconds on a laptop, and the prover also runs in the browser as WebAssembly.

## Write a circuit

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

The compiler picks the cheapest parameters that clear 128 bits, fills in the layout, and prints a cost report before anything is proved: compute units, proof size, upload transactions and whether verification fits in one transaction. A checker names the constraint, the row and the values when a witness is wrong.

```
cd crates/aspis-stark-circuit
cargo run --release --example circuit_demo -- fibonacci
```

## Or configure a ready-made one

Four circuits need no constraint writing. Each takes a small config struct and gives back a prover, a verifier and a cost report.

| Template | Proves |
|---|---|
| `allowlist` | Membership of a Merkle tree under a public root |
| `claim` | Membership plus a one-time nullifier bound to an application and a recipient |
| `preimage` | Knowledge of a Poseidon2 preimage of a public digest |
| `range_check` | A committed value lies inside public bounds |

```rust
use aspis_stark_gadgets::templates::{allowlist, AllowlistConfig, AllowlistPublic, AllowlistWitness};

let tpl = allowlist(AllowlistConfig::default())?;
let proof = tpl.prove(&AllowlistPublic { root }, &AllowlistWitness { secret, index, siblings })?;
assert!(tpl.verify(&AllowlistPublic { root }, &proof.bytes));
```

The gadgets behind them (Poseidon2 hash, Merkle path, range check, boolean, select) are in `crates/aspis-stark-gadgets`, and they are enough to rebuild the whole Aspis payment circuit.

## Use it from a program or a web page

A program checks a proof with one call and reads back which circuit and which public inputs were verified:

```rust
let public_hash = aspis_stark_cpi::invoke_verify(verifier, air, proof, &expected_air_id, &public_inputs)?;
```

A page proves in the browser, uploads the proof and returns when it is verified. The user approves one wallet transaction:

```ts
const aspis = createAspisStark({ rpc, cluster: "devnet" });
const result = await aspis.proveAndVerify({ circuit, inputs: trace, publicInputs, signer });
```

On devnet that call takes about four seconds from the start of the upload to a confirmed verification. Devnet program addresses and the recorded runs are in [`docs/DEVNET.md`](docs/DEVNET.md); the package guide is [`js/aspis-stark/README.md`](js/aspis-stark/README.md).

## Security

Registration accepts a circuit only if its parameters clear 128 bits, per proof and without grinding. The check is exact integer arithmetic, so a developer cannot pick unsafe settings.

`proofs/v2/starkgen` is a Lean 4 proof of that bound. For every circuit description that passes the registration checks, a prover without a valid witness is accepted with probability at most 2^-128 (`StarkGen.Bytecode.registered_concrete`). The theorem covers both format versions, circuits with and without copy links, and the masked layout. For the Aspis payment circuit the bound is below 0.701 × 2^-133 (`payment_concrete`). The proof is about the Lean model of the verifier and its registration checks, which follow the Rust function by function.

The proximity step uses [ArkLib](https://github.com/Verified-zkEVM/ArkLib)'s Lean formalisation of Theorem 4.6 of Ben-Sasson, Carmon, Haböck, Kopparty and Saraf (2025). That theorem is ArkLib's work, used here with thanks.

Witness masking is built in as an option of format version 2: a masked circuit keeps its witness in half the rows and fills the rest with randomness. `crates/aspis-stark/ZK-DESIGN.md` gives the construction, and `StarkGen/Zk` proves its core statement in Lean for fixed verifier challenges.

## What is here

| Path | Contents |
|---|---|
| `crates/aspis-stark` | The verifier core: sumcheck and circle-code opening over the Mersenne-31 field. `no_std`, no unsafe code. |
| `crates/aspis-stark-air` | The circuit description format, its validator, the registration rules and the constraint interpreter. `AIR-FORMAT.md` is the specification. |
| `crates/aspis-stark-circuit` | The circuit API, compiler, witness checker and cost report. |
| `crates/aspis-stark-gadgets` | Gadgets and the four ready-made circuits. |
| `crates/aspis-stark-prover` | A prover for any registered circuit, with a command-line tool. |
| `crates/aspis-stark-explain` | Says why a proof was rejected or a circuit refused, stage by stage. |
| `crates/aspis-stark-p3` | Runs small Plonky3 `Air` definitions over Mersenne-31 through the same compiler. |
| `crates/aspis-stark-client`, `crates/aspis-stark-cpi` | Rust client and command-line tool; the helper for calling the verifier from a program. |
| `crates/aspis-stark-wasm`, `js/aspis-stark` | The browser prover and the TypeScript package. |
| `programs/` | The on-chain verifier, an example calling program and the proof staging program. |
| `proofs/v2/starkgen` | The Lean 4 soundness proof. `STARKGEN.md` and `StarkGen/Bytecode/NOTES.md` give the theorem statements and the `#print axioms` record. |

## Tests

```
cargo test --workspace --release --all-features --exclude aspis-stark-client
```

The client's end-to-end tests run against the built programs. Build them with `programs/aspis-stark-verifier/build-sbf.sh` (Linux, Solana platform-tools v1.57), point `STARK_ELF_DIR` at the output, and run `cargo test -p aspis-stark-client --release`.

The Lean files build against the Aspis proof library (`proofs/v2/lean436` in the Aspis repository) with `proofs/v2/starkgen/check.sh`.

## Licence

MIT or Apache-2.0, at your option.
