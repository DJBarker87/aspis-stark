# aspis-stark

A general Circle STARK verifier for Solana. A circuit is registered on-chain as data, and a proof for it is verified natively inside one transaction, with no wrapping proof and no trusted setup.

The verifier is the one that settles [Aspis](https://github.com/DJBarker87/aspisZK) private payments, with the payment circuit's sizes turned into a configuration. Field arithmetic and Poseidon2 come from the published [`solmath-fields`](https://crates.io/crates/solmath-fields) crate.

## What is here

| Path | Contents |
|---|---|
| `crates/aspis-stark` | The verifier core: sumcheck and circle-code opening over the Mersenne-31 field, parametrised by rows, columns, queries and code rate. `no_std`, no unsafe code, one dependency. |
| `crates/aspis-stark-air` | The circuit description format, its validator, the registration check and the constraint interpreter. |
| `crates/aspis-stark-prover` | A prover for any registered circuit, with a command-line tool. |
| `proofs/v2/starkgen` | Lean 4 soundness model for any configuration. |

## Measured

| | |
|---|---|
| Aspis payment through the general verifier, worst case | 1,117,903 CU |
| The same payment through the hand-tuned verifier | 1,065,065 CU |
| Solana's per-transaction limit | 1,400,000 CU |
| Payment rules interpreted from a circuit description | 294,455 CU, against 258,065 hand-written |
| Registering a payment-sized circuit, including the 128-bit check | 979,835 CU |
| Proving the payment (1,024 rows) on a laptop | about 3 s, 65 KB proof |

The general verifier returns the same verdict and the same error as the Aspis payment verifier on four honest proofs and 4,139 altered ones, and passes the same 199 on-chain rejection tests. The general prover produces the Aspis prover's payment proof byte for byte. The interpreted payment rules agree with the hand-written ones on 10,000 random inputs and on real payment proofs. Those comparisons run against the Aspis sources and live in the Aspis repository.

## Circuits

A circuit description lists its columns, public inputs, constraint program, copy links and lookup slots. The constraint program is a small bytecode over the degree-5 extension field, with single instructions for a Poseidon2 round block, a lookup sum and a selector product. `AIR-FORMAT.md` in `crates/aspis-stark-air` is the specification.

Registration accepts a description only if it is well formed and its configuration clears 128 bits under the soundness bound below. The check is exact integer arithmetic and mirrors the Lean predicate `Config.ok128`.

Two example circuits are included and tested end to end: a Fibonacci sequence and a Poseidon2 hash chain.

```
cd crates/aspis-stark-prover
cargo run --release --example prove_air -- demo fib 10 13 21 out
cargo run --release --example prove_air -- prove out/air.bin out/trace.bin out/public.bin out/proof.bin
cargo run --release --example prove_air -- verify out/air.bin out/public.bin out/proof.bin
```

## Soundness

`proofs/v2/starkgen` proves, for every well-formed configuration, that an accepted proof has a valid witness behind it except with probability at most an explicit error bound, and that a configuration passing the registration check has a bound below 2^-128 (`StarkGen.IOP.guarantee_closed`, `guarantee_ok128`). The statement is per proof, with no grinding. The theorem takes the circuit's polynomial identities as premises, and the Aspis payment model's theorem `V2.Sound.IOP.guarantee` is recovered from it as a special case.

The proximity step uses [ArkLib](https://github.com/Verified-zkEVM/ArkLib)'s Lean formalisation of Theorem 4.6 of Ben-Sasson, Carmon, Haböck, Kopparty and Saraf (2025). That theorem is ArkLib's work, used here with thanks.

`STARKGEN.md` gives the layer structure, every theorem statement and the `#print axioms` record. The Lean files build against the Aspis soundness library (`proofs/v2/lean436` in the Aspis repository) with `check.sh`.

## Tests

```
cd crates/aspis-stark        && cargo test --release
cd crates/aspis-stark-air    && cargo test --release --features builder
cd crates/aspis-stark-prover && cargo test --release
```

## Licence

MIT or Apache-2.0, at your option.
