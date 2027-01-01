# aspis-stark on Solana devnet

Deployment and end-to-end client verification of `aspis-stark-verifier` and `aspis-stark-example-caller` on Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`, `solana-core 4.5.2`), reusing the deployed Aspis V2 staging program `aspis-upload`.

## Deployed programs

All three programs are Loader V3 upgradeable deployments under authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`, deployed with `--max-len` equal to the exact ELF byte length and verified bit-for-bit via `solana program dump` after deployment.

| Program | Status | Program ID | ProgramData | ELF bytes | ELF SHA-256 | Deploy transaction |
|---|---|---|---:|---:|---|---|
| `aspis-stark-verifier` | Fresh | `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` | `FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR` | 775,696 | `28892b9ca05ffa5dee5789b3d4ad3b019b2821115dd3797d1753d3e0d23a253f` | `2YApFbo8m1xjnED3SGywDM1LPxFrmEFAzRKSx15Azc2V8KEYiAEitZPBQvkcPuggCWtj8TAZrirz5PEw15gbaDHC` |
| `aspis-stark-example-caller` | Fresh | `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK` | `5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39` | 26,248 | `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df` | `5ZWEMePqG77zrSj9QMV9RLWZfjVpwVzJN7tMV4JTuUsXoh2AKsFU5Dt1BMGbDfsxDhtRK1TxVujzpqJv7Brew2v8` |
| `aspis-upload` | Reused | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `D49x4vbZeAgw43GdDxbeKtxrMwbpakUN8eEmGuGr6gEM` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | Reused from Aspis V2 devnet |

The upgrade authority is kept on devnet so that deployment SOL can be recovered by closing the programs later. Because the verifier program is upgradeable on devnet, AIR-account immutability on devnet rests on that upgrade authority (an immutable production deployment sets the upgrade authority to `None`).

`aspis-upload` is reused as-is: its accounts are header-free raw buffers derived via `CreateAccountWithSeed(payer, seed, upload_program_id)` with `WRITE = 0x01` and `CLOSE = 0x02`, so staging accounts for `aspis-stark` do not collide with any other consumer.

Deployment rent and fees (measured on devnet, rent rate 2,575 lamports/byte plus 329,600 lamports base):

| Item | Lamports |
|---|---:|
| `aspis-stark-verifier` program (422,300) + ProgramData (1,997,862,675) | 1,998,284,975 |
| `aspis-stark-example-caller` program (422,300) + ProgramData (68,034,075) | 68,456,375 |
| Deployment buffer write and deploy fees | 4,005,000 |
| Total deployment balance delta | 2,070,746,350 |

## Build recipe

Built on Linux x86_64 with `programs/aspis-stark-verifier/build-sbf.sh` (Solana platform-tools `v1.57`, `--arch v3`, `--offline -- --locked`):

```sh
CARGO_PROFILE_RELEASE_LTO=fat \
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
CARGO_PROFILE_RELEASE_OPT_LEVEL=2 \
CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false \
cargo-build-sbf --manifest-path programs/<name>/Cargo.toml \
  --sbf-out-dir <out> --tools-version v1.57 --arch v3 --offline -j 2 -- --locked
```

Build outputs:

- `aspis_stark_verifier.so`: 775,696 bytes, 0 frame overflows, largest stack frame 4,032 of 4,096 bytes (`aspis_stark::ok128::upper_le_pow2`).
- `aspis_stark_example_caller.so`: 26,248 bytes, 0 frame overflows, largest stack frame 424 of 4,096 bytes (`aspis_stark_cpi::program::invoke_verify_with_id`).

Deployed with Agave CLI `4.4.2` (`solana program write-buffer --max-len <elf-bytes>` followed by `solana program deploy --buffer <buf> --program-id <keypair> --upgrade-authority <payer> --max-len <elf-bytes>`).

## End-to-end client run on devnet

Run with the `aspis-stark` CLI example (`crates/aspis-stark-client/examples/aspis-stark.rs`) using default options (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, pre-send simulation on, proof-account hash check on, 0 priority fee). Proofs were generated off-chain with `aspis-stark-prover` (`prove_air`, `AirRandomness::Seed`, `b = 13`, 21 queries).

For each circuit, the run executed `cost`, `register`, a second `register` (confirming 0 transactions sent on an already-registered AIR), `upload`, `verify` through `aspis-stark-example-caller`, `close`, and `status`. All upload transactions were at most 1,202 bytes (under the 1,232-byte packet limit). All-zero chunks in the padded proof buffers (9 chunks per proof) were skipped automatically on fresh staging accounts.

### Registered AIRs

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register CU (devnet) | Register txs | `REGISTER_AIR` signature |
|---|---|---:|---|---|---:|---:|---|
| Fibonacci | `(10, 13, 21)` | 327 | `8cf3434275bf97e609d46f6d3320ff79ea1a0543e0e9cb14c1e4aa9ddf659f06` | `5etQRsNQHCMcyAxhbv1F8iJNdxkQQz8h7Cm3Lq6c69b` | 99,612 | 4 | `5PfcQtJs9D9EiZeB72vWrVdZcVjktoPXPnYtduxmSweA7sh6nToMNJrfn2XG9czaSQzU8Rh5aDUs3Rw6tMWC4dUG` |
| Fibonacci | `(12, 13, 21)` | 328 | `ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b` | `4YMcD78TF3M1HXHLvxnqpytRtRLBDEns2KLNAetWg4Yo` | 101,241 | 4 | `aUfGSgVzsb33hND274MCCG27rDyxf35ApQEa4XotARG5WSqZVtkVpJCpiC8dFzHi7HrWyhTJ2gLV7JBpnhbRppZ` |
| Poseidon2 chain | `(10, 13, 21)` | 2,275 | `2644f1aaace1e4a7de93c573391d32f2b3af59e2976cd60a6942438d029bd423` | `Fjx5qG45oGRspQAw2uTkyBALxMJiUM8fVcWh2XrPDe7` | 333,440 | 6 | `gEsFM7YKs9nKaYupkL5HsPKFV6xv3kkndE54JBZubZPgMtLoA3xAmmQM2E4NsskwXJx4P43PNQbdPdmcvP2imT3` |

### Verification CU, timing, fees, and rent

LiteSVM CU figures below are measured on the exact same production ELFs (`aspis-stark-client` test `litesvm.rs`, LiteSVM 0.16.0 / Agave 4.2.1); small differences (~1–2.4k CU) reflect fresh per-proof randomness (OOD sampling and query draws) and the Agave 4.5.2 vs 4.2.1 runtime.

| Circuit | Proof (B) | Upload txs (chunks) | Devnet verify CU | LiteSVM verify CU | CU limit | Upload (s) | Verify (s) | Upload to verify (s) | Verify tx (B) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Fibonacci `(10, 13)` | 58,796 | 54 (62) | 545,013 | 543,834 | 619,619 | 12.660 | 4.137 | 16.797 | 372 |
| Fibonacci `(12, 13)` | 71,648 | 66 (75) | 703,037 | 701,380 | 773,364 | 18.795 | 2.526 | 21.321 | 372 |
| Poseidon2 chain `(10, 13)` | 72,696 | 67 (76) | 847,798 | 850,199 | 1,009,016 | 14.392 | 2.386 | 16.778 | 552 |

Note: Fibonacci `(10, 13)` verify wall time (4.137 s) includes one-time creation of the payer's 73-byte example-caller record account (`5oCC8d24z2BJM9H1jRyuaaGkwLcQb4iFif9f8u3SaySfEt6P84Ck7XorQBuvmRJKUij2om4sEXmU7S8xERMtpnAh`, 517,575 lamports rent). Subsequent circuits reused that record account.

### Transaction signatures, rent, and fees (lamports)

| Circuit | Verify signature (slot) | Close signature (slot) | Proof rent refunded | AIR + record rent (non-refundable) | Total tx fees | Net lamports spent |
|---|---|---|---:|---:|---:|---:|
| Fibonacci `(10, 13)` | `vEd5KP3Lt3WgUPGwkfatKMFwEbkEoiWyAgrcE7tyHfeJh4B3roaQtyWvTexCDrRGhnAqZDqtoTuUpuCeVavLquU` (539476398) | `5ujxenuCVHw94doYGmAWTwcYC9jPAxnbJeUiSsiRg237ZaFQ18v4b38xNiFXY7JicKoB3JEuxv42n8eWkBZ33ohQ` (539476407) | 151,729,300 | 1,854,000 | 305,000 | 2,159,000 |
| Fibonacci `(12, 13)` | `3ezjpAJf8DvsaUJ9LozKoKnsXKBskRBVcSQiANupC1VMzMR8zZpL4LN2Gdja81yWk9wjnTHU8Pavp97s5ecrLTn9` (539476539) | `4VdCkAt97fk6VWL4i64qHBwyuLUsDP4evxP7XEz9BRA5HjspFG3PQCEdyWbPpXuj9HcnWqhP2C2K39AnWttUbkq3` (539476548) | 184,823,200 | 1,339,000 | 360,000 | 1,699,000 |
| Poseidon2 chain `(10, 13)` | `QgHjSegunw1gmpcvFkQ12t1pMC13Awa1jcgbkMX4yYWjiDiavnPPHmEZk7f8AfLos8b1DqQHdkkjREm682UeNjz` (539476657) | `4UJE4o9AxDu8BLfC2J7Ag7mNNmC6N9TnPL4eN2Z7eZEFhyn5SeCBoYJMgkxptHvQGodopADUAJfSAYonVQpFYrro` (539476666) | 187,521,800 | 6,352,525 | 375,000 | 6,727,525 |

Total net cost of the three end-to-end flows on devnet: 10,585,525 lamports (0.010586 SOL), matching the payer balance delta (1,606,167,391 to 1,595,581,866 lamports) exactly. All proof and description staging accounts were closed and refunded in full.
