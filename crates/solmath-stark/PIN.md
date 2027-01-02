# `solmath-stark` Pin Summary

- **Pin source commit:** `aspis-stark-pinlean` head (recorded in final commit message; Rust/ELF source `57e5c80ef55`; Lean replay source `1a5c5de36a0`).
- **Tools:** `rustc 1.94.1`, `cargo 1.94.1`, `solana-cargo-build-sbf 2.3.0`, Solana `platform-tools v1.57` (`rustc 1.95.0-dev`, `--arch v3`), `solana-core 4.5.2`, `charon 0.1.315` (`57aa2359bb3e...`), `aeneas 0d21a9ec` (`230ee9f0c490...`), `nightly-2026-09-17`, `Lean 4.36.0-rc2` (`b35cb10cf2ce`).

## Deployed Programs and Reproducible ELFs (Devnet `EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`)

| Program | Program ID | Size (B) | SHA-256 | Devnet slot | Max stack (B) |
|---|---|---:|---|---:|---:|
| `solmath_stark_verifier.so` | `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` | 924,288 | `2d070bf83f08f949acda4bb6ff58c10a8abaedb03a8170b0b0c637197d12c1c6` | 539741699 | 2,864 |
| `solmath_stark_example_caller.so` | `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK` | 30,576 | `e82b98ce81b9a58236bf7affbb54df2dc5ff458db57cc1a30fd9bf16464c9426` | 539742154 | 432 |
| `aspis_upload.so` (rebuilt / devnet) | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | 22,040 / 19,512 | `5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c` / `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | Reused | 104 |

All three binaries build bit-for-bit reproducibly from `/tmp/aspis-stark-build` with 0 stack overflows; both upgraded devnet binaries matched `solana program dump` byte-for-byte. LiteSVM `harness-ids` caller ELF: `30,576` B, SHA-256 `1762d5c6dd4e43c83dd0a8e753b228e10aef15d920fc14a5159570a3ca962abf`.

## Compute Table (sBPF v3, ELF `2d070bf8...`, Verifier / CPI Tx CU)

| Circuit | Desc (B) | Proof (B) | Static ceiling | Register CU (Devnet / LiteSVM) | LiteSVM verify / tx CU | Devnet verify / tx CU |
|---|---:|---:|---:|---|---:|---:|
| Payment V2 declared (`own0`) | 9,067 | 65,372 | 1,306,362 | existing / 744,850 | 988,845 / 993,530 | 988,845 / 993,530 |
| Payment V2 declared (`own1`) | 9,067 | 65,372 | 1,306,362 | existing / 744,850 | 992,306 / 996,991 | 992,306 / 996,991 |
| `allowlist` default (`A=922`) | 2,376 | 61,548 | 1,070,383 | 230,366 / 230,366 | 800,548 / 804,415 | 799,681 / 810,653 |
| `claim` default (`A=922`) | 2,761 | 64,788 | 1,139,822 | 281,180 / 282,680 | 863,823 / 867,725 | 863,543 / 874,550 |
| `preimage` default (`A=922`) | 1,452 | 61,548 | 1,045,342 | 166,402 / 167,902 | 780,069 / 783,933 | 780,557 / 791,526 |
| `range_check` default (`A=922`) | 3,376 | 65,184 | 1,154,544 | 276,106 / 274,606 | 868,081 / 871,970 | 873,486 / 884,480 |
| `fib-n10-b13` (unmasked) | 327 | 58,796 | 610,859 | existing / 113,168 | 495,248 / 499,069 | 494,139 / 497,959 |
| `chain-n10-b13` (unmasked) | 2,275 | 72,696 | 961,824 | existing / 226,961 | 758,775 / 762,946 | 765,320 / 769,289 |
| `fib-n12-b13` (LiteSVM) | 328 | 71,648 | 764,474 | — / 115,015 | 677,641 / 681,513 | — |
| Payment V2 plain (LiteSVM) | 8,967 | 65,372 | 1,183,937 | — / 744,561 | 957,189 / 961,874 | — |

Devnet template tx CU above is `SOURCE_BOUND_INLINE` (`SOURCE_BOUND_ACCOUNT` adds `205` CU); LiteSVM template tx CU is unbounded `SOURCE_INLINE`. LiteSVM unmasked templates (`alu`/`clu`/`pru`/`rcu`): `764,906` / `804,739` / `632,264` / `705,815` verifier CU.

## Registration Test (`fits128`) and Protocol Limits

- **Specification:** `8cea0068b0ae295a46667c3e29cd1f8dc2c4a1a1` (`StarkGen/FiatShamir/Discharge/{FITS128-SPEC.md,FitsInteger.lean}`). `ok128::fits128` checks `(2^92 + 1) * U + j * (W >> 164) <= W >> 36` in checked `u128` and 48-limb arithmetic at `REGISTER_AIR` only, returning `Error::Security` (`0x118`).
- **Vector counts (`fits128-vectors.tsv`, SHA-256 `3ed44e5b...`, 14,740 rows):** `5,570` stay accepted (all 8 shipped circuits), `42` accepted -> rejected (`Error::Security`), `9,128` stay rejected, `0` disagreements (`7,495` validated rows cross-checked against `solmath_stark::config_ok128`).
- **CPI public-input cap:** `public_buffer_len(air) <= 10,239` B (`10,236` B M31-aligned; `Error::PublicTypes`, `0x108`), confirmed on devnet (`10,412` B refused at `register.rs:29`, `30,331` CU). S12 `ScopeDomains`: `0x127`. Caller record: `105` B (`WrongBound` `0x53544b07`).

## Three-Crate Charon / Aeneas Translation (`emit_all_crates.sh`)

| Target | Crate / features | Defs (total / non-loop / loops) | Failing | Local opaque | Timeouts | `sorry` |
|---|---|---:|---:|---:|---:|---:|
| `stark` | `crates/solmath-stark` | 405 (193 / 212) | 0 | 0 | 0 | 0 |
| `air` | `crates/solmath-stark-air` (default) | 797 (438 / 359) | 0 | 0 | 0 | 0 |
| `air_builder` | `crates/solmath-stark-air --features builder` | 159 (77 / 82) | 0 | 0 | 0 | 0 |
| `prover` | `crates/solmath-stark-prover --features serial` | 819 (341 / 478) | 0 | 0 | 0 | 0 |
| **Total** | **3 crates / 4 targets** | **2,180 (1,049 / 1,131)** | **0** | **0** | **0** | **0** |

Committed header slice `SolmathStarkAirHeader` (`emit_slices.sh`, zero overlay) regenerated from pinned source (`Types.lean` `a214162e...`, `Funs.lean` `41638054...`); `StarkGen/Translate/HeaderRefinement.lean` compiles unchanged (exit `0`, standard axioms only).

## Proof Record (Lean 4.36.0-rc2)

- **Replay counts:** `817 / 817` `StarkGen` model-closure modules pass from an empty object directory (`797.12` s wall, peak `5,835,504` KiB, `0` swaps); `820 / 820` active tree modules pass including `SolmathStarkAirHeader.{Types,Funs}` and `HeaderRefinement.lean`; `0` `sorry`; all headline declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Headline theorems (Lean model with SHA-256 modelled as a random oracle; Rust-to-model refinement is future work):**
  - `StarkGen.FiatShamir.Discharge.registered_proof_bound` (`proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/Headline.lean`): per-proof soundness `<= 2^-128` for every `Registered128` + `Scope` circuit (built-in or declared mask, bound or unbound seed).
  - `StarkGen.FiatShamir.Discharge.registered_work_bound` (`proofs/v2/starkgen/StarkGen/FiatShamir/Discharge/Headline.lean`): work-normalised soundness `<= (1 + 2^-92) * L / 2^128 + J(L)` for `L` oracle queries.
  - Eight certified instances (`Certified.lean`, `Shipped.lean`): `fibonacci128`, `payment128_v1`, `payment128_v2`, and `Fixtures.{Chain,Preimage,RangeCheck,Claim,Allowlist}.certified128`.
  - `StarkGen.Zk.Prefix.Seeded.SourceModel.Variable.Requests.model` (`proofs/v2/starkgen/StarkGen/Bytecode/SeededModel.lean`): multi-proof statistical hiding for registered, scoped built-in masked circuits under an adaptive random-oracle caller.
  - `StarkGen.Bytecode.DeclaredZk.compact_zk` (`proofs/v2/starkgen/StarkGen/Bytecode/DeclaredZk/Weights.lean`): declared compact payment layout weights equal `paymentZk`.
  - `StarkGen.prox_of_johnson` (`proofs/v2/starkgen/StarkGen/ProxProof.lean`): Johnson-regime curve proximity gap via vendored ArkLib BCH+25 Theorem 4.6.
  - `StarkGen.Translate.Header.view_header_of_decodes_registered` (`proofs/v2/starkgen/StarkGen/Translate/HeaderRefinement.lean`): translated `air::view_header` refines Lean `Wire.directory` and `Checks.formatOk`.

## Pointers

- Build, benchmarks, and verification gates: `crates/solmath-stark/PIN-CANDIDATE.md`
- Three-crate extraction digests and slice check: `proofs/v2/starkgen/translate/PIN-TRANSLATION.md`
- Clean Lean replay and axioms audit: `proofs/v2/starkgen/REPLAY-PIN.md`
- Devnet deployments, upgrades, VERIFY flows, and refusals: `crates/aspis-stark-program/DEVNET.md`
