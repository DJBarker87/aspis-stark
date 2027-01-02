# solmath-stark

solmath-stark is a general STARK verifier for Solana. The program registers any circuit as on-chain data and verifies proofs natively in a single transaction, including the Aspis private payment at 988,845 CU on devnet. STARK proofs on Solana are normally wrapped in an outer proof or split across transactions to stay under the 1,400,000 CU limit. Because the on-chain Circle STARK verifier computes only hashes, verification needs no wrapping proof, no trusted setup, and no elliptic-curve assumption for a quantum computer to break. On-chain registration enforces a 128-bit security level, proved in Lean 4 for every accepted circuit.

| Circuit | Rows | Verify (on devnet) | Full tx (on devnet) | Proof |
|---|---:|---:|---:|---:|
| Fibonacci | 1,024 | 494,139 CU | 497,959 CU | 58,796 B |
| Poseidon2 hash chain | 1,024 | 765,320 CU | 769,289 CU | 72,696 B |
| Preimage (10 elements), with witness masking | 1,024 | 780,557 CU | 791,526 CU | 61,548 B |
| Allowlist (Merkle depth 20), with witness masking | 1,024 | 799,681 CU | 810,653 CU | 61,548 B |
| Claim (Merkle depth 20), with witness masking | 1,024 | 863,543 CU | 874,550 CU | 64,788 B |
| Range check (30-bit), with witness masking | 1,024 | 873,486 CU | 884,480 CU | 65,184 B |
| Aspis private payment (transfer) | 1,024 | 988,845 CU | 993,530 CU | 65,372 B |
| Aspis private payment (withdrawal) | 1,024 | 992,306 CU | 996,991 CU | 65,372 B |
| Solana's per-transaction limit | | | 1,400,000 CU | |

The deployed 924,288-byte program verified all eight circuits on Solana devnet, with addresses, registration costs (166,402 to 281,180 CU on devnet for the four ready-made circuits), and signatures in [`docs/DEVNET.md`](docs/DEVNET.md). The verifier generalises the [Aspis](https://github.com/DJBarker87/aspisZK) payment verifier to any circuit over the Mersenne-31 field and shares [`solmath-fields`](https://crates.io/crates/solmath-fields) with the native and WebAssembly provers.

## Write a circuit

You describe a circuit in Rust, register the compiled circuit on-chain once, and any Solana program can then verify proofs for your circuit.

```rust
use solmath_stark_circuit::*;

let mut c = Circuit::new(rows(256));
let (a, b) = (c.column("a"), c.column("b"));
let [p0, p1, out] = c.public_inputs();

c.on_first_row(a.eq(p0));
c.on_first_row(b.eq(p1));
c.on_transition(a.next().eq(b));
c.on_transition(b.next().eq(a + b));
c.on_last_row(b.eq(out));
```

The compiler picks the cheapest parameters that clear 128 bits, lays out the columns, and prints compute units, proof size, upload count, and single-transaction fit before you prove. When a witness is wrong, the local checker reports the constraint name, the failing row, and the cell values. Pass `active_rows(r)` and `c.masked(true)` to mask the witness, gating active rows in an interval and filling the remaining cells with fresh randomness.

```
cd crates/solmath-stark-circuit
cargo run --release --example circuit_demo -- fibonacci
```

## Use a ready-made circuit

Four ready-made circuits in `crates/solmath-stark-gadgets` need no constraint writing. Pass a config struct to get a compiled circuit, prover, local verifier, and cost report; each masks the witness and binds an optional recipient payload by default.

| Circuit | Proves |
|---|---|
| `allowlist` | Merkle tree membership under a public root |
| `claim` | Membership plus a one-time claim nullifier bound to an application and recipient |
| `preimage` | Knowledge of a Poseidon2 preimage of a public digest |
| `range_check` | A committed value lies within public bounds |

```rust
use solmath_stark_gadgets::templates::{allowlist, encode_bytes32, AllowlistConfig, AllowlistPublic, AllowlistWitness};

let tpl = allowlist(AllowlistConfig::default())?;
let public = AllowlistPublic { root, bound: encode_bytes32(&recipient).to_vec() };
let proof = tpl.prove(&public, &AllowlistWitness { secret, index, siblings })?;
assert!(tpl.verify(&public, &proof.bytes));
```

## Verify a proof from a program or a web page

A Solana program verifies a proof in one cross-program call through `solmath-stark-cpi`. The helper invokes the verifier and authenticates the return data against the expected circuit identifier and public inputs.

```rust
let public_hash = solmath_stark_cpi::invoke_verify(verifier, air, proof, &expected_air_id, &public_inputs)?;
```

In browsers and Node, `@solmath/stark` proves in WebAssembly, uploads chunks in parallel, verifies on-chain, and refunds staging rent after one wallet approval ([`js/solmath-stark/README.md`](js/solmath-stark/README.md)).

```ts
const stark = createSolmathStark({ rpc, cluster: "devnet" });
const result = await stark.proveAndVerify({ circuit, inputs: trace, publicInputs, signer });
```

## Security

On-chain registration computes in exact integer arithmetic the same inequality that the Lean proof uses. [`docs/DEVNET.md`](docs/DEVNET.md) records six confirmed devnet refusal transactions.

In [`Headline.lean`](proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/Headline.lean), two Lean 4 theorems bound every accepted circuit in a Lean model of the verifier with SHA-256 as a random oracle. Within one verification's hash budget, an attacker without a valid witness produces an accepted proof with probability at most 2^-128 (`registered_proof_bound`). For an attacker making L hash calls, the acceptance probability without a valid witness is at most (1 + 2^-92) L / 2^128 plus a collision term (`registered_work_bound`). All 820 Lean modules that the proofs depend on were rebuilt from scratch, and the theorems use only Lean's three standard axioms.

The Reed-Solomon proximity theorem is proved from [ArkLib](https://github.com/Verified-zkEVM/ArkLib)'s Lean formalisation of Theorem 4.6 of Ben-Sasson, Carmon, Haböck, Kopparty and Saraf (2025). Separate Lean theorems cover witness hiding for built-in witness masking and equate the payment circuit's declared mask weights to the Aspis payment mask.

Charon and Aeneas translate the verifier (`solmath-stark`, 405 definitions), the circuit crate (`solmath-stark-air`, 797 default and 159 builder definitions), and the prover (`solmath-stark-prover`, 819 definitions) into 2,180 Lean definitions with nothing failing or opaque. The header decoder is already proved against the wire model, and full translation lets the Rust code itself be connected to the model next.

## Repository layout

| Path | Contents |
|---|---|
| `crates/solmath-stark` | Circle STARK verifier core over Mersenne-31 (`no_std`, no unsafe code). |
| `crates/solmath-stark-air` | Circuit format, validator, registration checks, interpreter, and [`AIR-FORMAT.md`](crates/solmath-stark-air/AIR-FORMAT.md). |
| `crates/solmath-stark-circuit` | Rust circuit builder, compiler, witness checker, and cost report. |
| `crates/solmath-stark-gadgets` | Circuit gadgets and the four ready-made circuits. |
| `crates/solmath-stark-prover` | Prover library and CLI for any registered circuit. |
| `crates/solmath-stark-explain` | Stage-by-stage diagnostics for rejected proofs and refused circuits. |
| `crates/solmath-stark-p3` | Adapter for small Plonky3 `Air` definitions over Mersenne-31. |
| `crates/solmath-stark-client`, `crates/solmath-stark-cpi` | Rust client, CLI, and cross-program invocation helper. |
| `crates/solmath-stark-wasm`, `js/solmath-stark` | WebAssembly prover and `@solmath/stark` TypeScript package. |
| `programs/` | On-chain verifier, example caller, and proof staging programs. |
| `proofs/v2/starkgen` | Lean 4 proofs ([`Headline.lean`](proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/Headline.lean)) and Charon/Aeneas translation scripts. |

## Tests

```
cargo test --workspace --release --exclude solmath-stark-client
cargo test -p solmath-stark-air --features builder --release
```

For client tests, build on Linux with `programs/solmath-stark-verifier/build-sbf.sh` (Solana platform-tools v1.57), set `STARK_ELF_DIR`, and run `cargo test -p solmath-stark-client --release`. Replay the Lean 4 proofs with `proofs/v2/starkgen/check.sh` in a workspace assembled by `proofs/v2/starkgen/workspace.sh`.

## Licence

MIT or Apache-2.0, at your option.
