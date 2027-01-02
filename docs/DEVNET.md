# solmath-stark on Solana devnet

Deployment, in-place upgrades, and end-to-end client verification of `solmath-stark-verifier` and `solmath-stark-example-caller` on Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`, `solana-core 4.5.2`), reusing the deployed Aspis V2 staging program `aspis-upload`.

## Deployed programs

All three programs are Loader V3 upgradeable deployments under authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`, verified bit-for-bit via `solana program dump` after deployment and after each in-place upgrade.

| Program | Status | Program ID | ProgramData | ELF bytes | ELF SHA-256 | Latest deploy/upgrade transaction (slot) |
|---|---|---|---:|---:|---|---|
| `solmath-stark-verifier` | Upgraded | `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` | `FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR` | 924,288 | `00d45d06954e9353f79e9c8e0349a5a28b0596f1c4662188f6212a831753f025` | `5gw8BqwjBmADa1qSMGD788uBB5YbQuAfFJCRurjzbMxsLk11zCU22HfMuGRLUAhwxWJ8WeoPbiDAnHSLhEiaHMHg` (539818684) |
| `solmath-stark-example-caller` | Upgraded | `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK` | `5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39` | 30,576 | `c9f82c93fce95556f07e3a09dbe35fe94667b9049c1aa47cc376f9aae40c02db` | `sqCvu3YMDM5UtoWmn6r1KsYcj4sWe22RUr9jRR59NjJKDbjC8SSBAk9yeQAXiLLRRLF7D3ovvmKvUuPYpzAqebq` (539818098) |
| `aspis-upload` | Reused | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `D49x4vbZeAgw43GdDxbeKtxrMwbpakUN8eEmGuGr6gEM` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | Reused from Aspis V2 devnet |

The upgrade authority is kept on devnet so that deployment SOL can be recovered by closing the programs later. Because the verifier program is upgradeable on devnet, AIR-account immutability on devnet rests on that upgrade authority (an immutable production deployment sets the upgrade authority to `None`).

`aspis-upload` is reused as-is: its accounts are header-free raw buffers derived via `CreateAccountWithSeed(payer, seed, upload_program_id)` with `WRITE = 0x01` and `CLOSE = 0x02`, so staging accounts for `solmath-stark` do not collide with any other consumer.

### Deployment and in-place upgrade history

1. **Initial v1 deployment** (slot 539474916):
   - `solmath-stark-verifier`: 775,696 B, sha256 `28892b9ca05ffa5dee5789b3d4ad3b019b2821115dd3797d1753d3e0d23a253f`, tx `2YApFbo8m1xjnED3SGywDM1LPxFrmEFAzRKSx15Azc2V8KEYiAEitZPBQvkcPuggCWtj8TAZrirz5PEw15gbaDHC`.
   - `solmath-stark-example-caller`: 26,248 B, sha256 `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df`, tx `5ZWEMePqG77zrSj9QMV9RLWZfjVpwVzJN7tMV4JTuUsXoh2AKsFU5Dt1BMGbDfsxDhtRK1TxVujzpqJv7Brew2v8`.
   - Deployment balance delta (rent rate 2,575 lamports/byte + 329,600 lamports base): 2,070,746,350 lamports (`solmath-stark-verifier` 1,998,284,975 + `solmath-stark-example-caller` 68,456,375 + fees 4,005,000).

2. **In-place v2 upgrade** (adding v2 AIR format, prefix masking, lane-packed/run-encoded schedules, S8–S11 registration enforcement):
   - `solmath-stark-verifier` ProgramData extended by 110,320 bytes (775,696 to 886,016 bytes): tx `5MJjsH3LXTCMrVGQE1VtTdHgdR8KEjHPigZovqnNwrNiHAYKca2c5qJnfsGuSsChRi5RLfumRem3yC6xcMbafzdQ` (slot 539536584), 284,079,000 lamports (284,074,000 rent + 5,000 fee).
   - `solmath-stark-example-caller` upgraded in place: 26,248 B, tx `5Dso3WWWuotnUVqGxCeLpQ95PRDQb6rEVgFaiRsJDC7ms7RqdRpRbGCsSXoj45eMc1VM5yjR9kLiXQvNuQZcXKgC` (slot 539537888), 165,000 lamports fees (buffer rent refunded atomically).
   - `solmath-stark-verifier` upgraded in place: 886,016 B, sha256 `37d3b0dca6fc374f3130ebec914605fa6bc950f229ed49a5e208b8404452f82d`, tx `C97rpMnmivaXyxk26LqvjgRx73qk6rMvzHCjnKqCogSbMoWhRDXs5gfGDhQjjCMgkvNeiiHbkMXrxtvGP5SRPTx` (slot 539538567), 4,940,000 lamports fees (buffer rent refunded atomically).

3. **In-place active-row and S9 distinct-helper upgrade** (adding `FLAG_INTERVAL` / `FLAG_ACTIVE_RUNS` multilinear gating and rule S9 `Error::ScopeHelperAlias` = `0x126`):
   - `solmath-stark-verifier` ProgramData extended by 11,136 bytes (886,016 to 897,152 bytes): tx `54eJmddZQTo14HTVVhAFzVGAmc3MkRjnQNzPHoEc2uFTS4ANrj5ArcqQx13pG5858pXUQvkwWAmhaMfnsy3988Py` (slot 539569306), 28,680,200 lamports (28,675,200 rent + 5,000 fee).
   - `solmath-stark-example-caller` upgraded in place: 26,248 B, sha256 `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df`, tx `2Q2mqp3Cxs6gS7dRJkkKY1G4Gj4YFGfRMYgeZHh6xfYUDQBuJyjE3cXhQAXNKTRaZuqNLwQ6BfxRnaQTkov2y5Ly` (slot 539570180), 165,000 lamports fees (buffer rent 68,013,475 refunded atomically).
   - `solmath-stark-verifier` upgraded in place: 897,152 B, sha256 `65ee3d8c77450cdbc110af39c4b7282e80839d34efd405b6144334da4de455de`, tx `VqzTwHia7kqDCgRZ5oXXWQ6jstQYjUouLPtjN7gAcCf4fkLHPdxCCXrtwWpZ2Fwxmn8GfvEJ82FpDHwdEZ4GFUo` (slot 539570744), 5,000,000 lamports fees (buffer rent 2,310,591,275 refunded atomically).

4. **In-place author-declared mask placement upgrade** (adding `FLAG_DECLARED = 32` for author-declared mask coefficient positions and boundary weights, alongside active-row masking and S9):
   - `solmath-stark-verifier` ProgramData extended by 13,760 bytes (897,152 to 910,912 bytes): tx `2bAtcaA82ReMxdE7Gd8S2UUqwsjajjhUnKubjkFr7sMTzZqyNQHA6Z138aCJDy1oemE4vwjTQNDJaCV69vCof8AB` (slot 539587843), 35,437,000 lamports (35,432,000 rent + 5,000 fee).
   - `solmath-stark-example-caller` unchanged: built ELF (26,248 B, sha256 `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df`) is bit-identical to the deployed slot-539570180 binary.
   - `solmath-stark-verifier` upgraded in place: 910,912 B, sha256 `a17cab7ed6385e31350c0ca8240c0165a7711846cecbd9ca22fa1c7fc8c62d27`, tx `5t9ePJ31Ax5QtzYicwzxaBVnCDACZtpSkXRtgi3BNJuzFmpBV2WajvBHRYvbK526GyXwycPrfWBHGabhpnzdD4cu` (slot 539589013, 2,370 CU), 5,120,000 lamports fees (buffer rent 2,346,023,275 refunded atomically).

5. **In-place pin2 upgrade** (adding sBPF v3 VERIFY compute reductions, per-submission integer `fits128` registration test (`0x118`), S12 domain-separation check (`0x127`), B3 `10,239`-byte public-input cap (`0x108`), B1 authenticated/delegated `105`-byte caller record, and F3 trailing-bound CPI verification `SOURCE_BOUND_INLINE` / `SOURCE_BOUND_ACCOUNT`):
   - Authority balance before upgrade: `10,178,875,492` lamports.
   - `solmath-stark-verifier` ProgramData (`FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR`) extended by 13,376 bytes (910,912 to 924,288 bytes): tx `3KwTwYZ9KV4JXo7VpKAxruCVcGD84FDteaA85GhkBLThCvWqxgv3ukMq1FdTEMTFWv1w4GzdqZTkxQKn5n9ChLYb` (slot 539741218, 2,520 CU), 34,448,200 lamports (34,443,200 rent + 5,000 fee).
   - `solmath-stark-verifier` upgraded in place: 924,288 B, sha256 `2d070bf83f08f949acda4bb6ff58c10a8abaedb03a8170b0b0c637197d12c1c6`, tx `KNDWPNSaUMdw4KLcuMQN8mWS7pQCDm751htV11hQimvovbK6sZacQGwhaknLqhcodFWSVoWLtbddF1hrdYYwpd1` (slot 539741699, 2,370 CU), 4,585,000 lamports fees (buffer rent refunded atomically).
   - `solmath-stark-example-caller` ProgramData (`5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39`) extended by 10,240 bytes (26,248 to 36,488 bytes, minimum Loader V3 increment): tx `2nEBueuaMAguKHRgtEFz9V6gc9isPPnyyzxuwomaBqbdemvpXS14HcCMAvqHH3ohxudAmxhFk4CLwghRFfc4vX5E` (slot 539742066, 2,520 CU).
   - Record account migration (73 B to `RECORD_BYTES = 105` B with 32-byte zeroed delegate slot, preserving existing 73-byte record contents and topping up 82,400 lamports rent each to 599,975 lamports): temporary authority-gated resize binary deployed in tx `MxPwy6WD14hUUK7b2677j91utMgHCWDdFEw9CpgjfEypAFZVEdSYzfrXNdkih31gFUikHN653fyZLXx5pPiHDfp` (slot 539742101); all three existing caller record accounts (`Bc6yb3WP9WeG3LaEPVYw1a9LxzLoTaD5gKxJ2MyKKdRo` count=37, `EVn2RCLdMcFvKdPuGhf5dT9nK6EADpWzz9oXCUghDxv` count=4, `AsCf4faBkwz64ZR12Ms7NQPEdVEkq8YnW8Uq4xMMBiHf` count=4) resized in place in tx `5mj5GYu4wG56DjX3GzG1xYN33MiZ1yjoCsDNyo3LXvkZ1FZA4UD2U6MayPkq6DAuLUgw2ojyxx2sgck4ZsVQvb7i` (slot 539742116, 1,531 CU).
   - `solmath-stark-example-caller` extended for final ELF in tx `38s8SmgoUJbiFtYhnLV2R69uvyiejpYX3EADUkUtTqEtedscuCccjRse5Zdm8qi2xdXeREFE4mYhSAbQCAaiEyUD` (slot 539742138, 5,040 CU) and upgraded in place to the pinned reproducible ELF: 30,576 B (ProgramData truncated to 30,576 B), sha256 `e82b98ce81b9a58236bf7affbb54df2dc5ff458db57cc1a30fd9bf16464c9426`, tx `2JN1KrmXkzUPgusapuJFgjerjycnHGSB5ds2CX5mSSsiYdaApUxmc7cxwRZqRYCLQx19k7nrkdKZCS5vETR3QHJq` (slot 539742154, 2,370 CU).
   - `aspis-upload` (`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`) unchanged (deployed 19,512 B binary remains wire-compatible; reproducible build from `7898c12bd83` verified at 22,040 B, sha256 `5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c`).

6. **In-place renamed-tree upgrade** (rebuilt from public revision `ca148b7` in the recorded layout; same ELF sizes and semantics, updated crate/program names):
   - Authority balance before upgrade: `10,097,463,017` lamports (`10.097463017` SOL).
   - `solmath-stark-example-caller` upgraded in place (ProgramData `5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39`, `30,576` B, no extend needed): `30,576` B, sha256 `c9f82c93fce95556f07e3a09dbe35fe94667b9049c1aa47cc376f9aae40c02db`, tx `sqCvu3YMDM5UtoWmn6r1KsYcj4sWe22RUr9jRR59NjJKDbjC8SSBAk9yeQAXiLLRRLF7D3ovvmKvUuPYpzAqebq` (slot `539818098`, `2,370` CU), `185,000` lamports fees (buffer `71N7NWHrMzRXv5g4uP8iKSmzeX6hV73cnUZFYLdeR7aG` rent `79,158,075` lamports refunded atomically; authority balance after caller upgrade: `10,097,278,017` lamports).
   - `solmath-stark-verifier` upgraded in place (ProgramData `FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR`, `924,288` B, no extend needed): `924,288` B, sha256 `00d45d06954e9353f79e9c8e0349a5a28b0596f1c4662188f6212a831753f025`, tx `5gw8BqwjBmADa1qSMGD788uBB5YbQuAfFJCRurjzbMxsLk11zCU22HfMuGRLUAhwxWJ8WeoPbiDAnHSLhEiaHMHg` (slot `539818684`, `2,370` CU), `5,150,000` lamports fees (buffer `BNzpr31GXGicH2tZ6E4NmKvWJ4nWcusRcQjB21cUHZNA` rent `2,380,466,475` lamports refunded atomically; authority balance after verifier upgrade: `10,092,128,017` lamports).
   - `aspis-upload` (`6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk`) unchanged.

### Deployed-binary verification

Both deployed programs were dumped from devnet and compared byte-for-byte against the built ELFs:

```sh
solana -u "$DEVNET_RPC_URL" program dump JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x dumped_verifier.so
solana -u "$DEVNET_RPC_URL" program dump 5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK dumped_caller.so
shasum -a 256 solmath_stark_verifier.so dumped_verifier.so
shasum -a 256 solmath_stark_example_caller.so dumped_caller.so
```

Results (bit-identical via `cmp -s`):

- `solmath_stark_verifier.so` / `dumped_verifier.so`: 924,288 bytes, SHA-256 `00d45d06954e9353f79e9c8e0349a5a28b0596f1c4662188f6212a831753f025`.
- `solmath_stark_example_caller.so` / `dumped_caller.so`: 30,576 bytes, SHA-256 `c9f82c93fce95556f07e3a09dbe35fe94667b9049c1aa47cc376f9aae40c02db`.

## Build recipe

Built on Linux x86_64 with `programs/solmath-stark-verifier/build-sbf.sh` (Solana platform-tools `v1.57`, `--arch v3`, `--offline -- --locked`):

```sh
CARGO_PROFILE_RELEASE_LTO=fat \
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 \
CARGO_PROFILE_RELEASE_OPT_LEVEL=2 \
CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false \
cargo-build-sbf --manifest-path programs/<name>/Cargo.toml \
  --sbf-out-dir <out> --tools-version v1.57 --arch v3 --offline -j 2 -- --locked
```

Current build outputs:

- `solmath_stark_verifier.so`: 924,288 bytes, 0 frame overflows, largest stack frame 2,864 of 4,096 bytes (`solmath_stark::fold::final_message_at_g`).
- `solmath_stark_example_caller.so`: 30,576 bytes, 0 frame overflows, largest stack frame 432 of 4,096 bytes (`solmath_stark_cpi::program::invoke_verify_with_id`).

### Build reproducibility

Two independent builds of `programs/solmath-stark-verifier` from the same source tree at revision `45c08fddea2` (unchanged in `Cargo.toml`, `Cargo.lock`, `crates/`, and `programs/` through `a820e952473`, which touched only Markdown documentation) produce the exact same ELF size (`910,912` bytes) but different SHA-256 digests when built from different checkout paths (for example, `a17cab7e…` vs `9eb75bff…`, or two clean test checkouts `3529e73906d375c1…` vs `c36c5437b36401c1…`, differing in `61,546` bytes across `.rodata` and `.text`).

Cause:

- Cargo hashes the canonical absolute filesystem path (`file://<realpath>`) of every local `path = "…"` dependency into its `-C metadata` disambiguator (`Cs<11-char>` in Rust v0 symbol mangling).
- Across two checkout paths with the same toolchain (`solana-cargo-build-sbf 2.3.0`, platform-tools `v1.57`, `rustc 1.95.0-dev (ae660768a 2026-08-17)`, LLVM `22.1.2-rust-dev`), all `std`/`core`/`alloc` and crates.io dependency metadata hashes stay identical; only the three local path crates (`solmath_stark`, `solmath_stark_air`, `solmath_stark_verifier`) change metadata hash.
- No absolute workspace paths are embedded in the stripped `.so` (`.rodata` contains only crate-relative source paths such as `src/lib.rs`), and disassembly contains the exact same multiset of `305` functions with identical instruction counts. The changed mangled names alter fat-LTO / linker placement order in `.text` and `.rodata`, permuting addresses and offsets while preserving the `910,912`-byte size.
- Rebuilding from the same canonical source path into a different `OUT_DIR` / `CARGO_TARGET_DIR` is bit-for-bit identical (`3529e73906d375c1ffb01f53960d06baf54bd5c7e0fe94600540a94cf4791150` across two independent target directories).

Exact reproducible build command (Linux x86_64, `solana-cargo-build-sbf 2.3.0`, Solana platform-tools `v1.57`): extract the git revision to a fixed canonical path (for example `/tmp/aspis-stark-build` or `/src` in a container) before building so local path dependencies receive identical Cargo metadata hashes:

```sh
programs/solmath-stark-verifier/build-recorded-layout.sh ca148b7 \
  programs/solmath-stark-verifier /tmp/aspis-stark-out/verifier
programs/solmath-stark-verifier/build-recorded-layout.sh ca148b7 \
  programs/solmath-stark-example-caller /tmp/aspis-stark-out/caller
```

The script extracts the revision to `BUILD_DIR=/tmp/aspis-stark-build`, moves the workspace manifest and `Cargo.lock` into `aspis-stark-workspace/` (the layout of the deployed build, with each member naming that directory in `package.workspace`), and runs `cargo-build-sbf` with the profile variables above. Revision `ca148b7` holds the current deployed sources (`00d45d06…f025` verifier, `c9f82c93…02db` caller); passing `108b1ce` with `programs/aspis-stark-verifier` and `programs/aspis-stark-example-caller` reproduces the prior slot-539741699 / slot-539742154 binaries (`2d070bf8…12c1c6` and `e82b98ce…9426`). `aspis-upload` is its own workspace with its own `Cargo.lock`; `programs/solmath-stark-verifier/build-sbf.sh programs/aspis-upload <out>` reproduces the 22,040-byte build (`5f0829cb…`).

Passing the same fixed `BUILD_DIR` (with `--features harness-ids` when building the LiteSVM caller variant) reproduces the `.so` byte-for-byte regardless of `OUT_DIR`, `CARGO_TARGET_DIR`, or the caller's checkout path.

## End-to-end client verification on devnet (post-upgrade, ELF `00d45d06...`)

Run against upgraded `solmath-stark-verifier` (`00d45d06954e9353f79e9c8e0349a5a28b0596f1c4662188f6212a831753f025`, slot `539818684`) and `solmath-stark-example-caller` (`c9f82c93fce95556f07e3a09dbe35fe94667b9049c1aa47cc376f9aae40c02db`, slot `539818098`) with `solmath-stark-client` defaults (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, 0 priority fee). All proof, description, and public-input staging accounts were closed and refunded in full after each flow.

### Fresh circuit registration

One previously unregistered circuit (`fib_n10_b14_q19`, unmasked Fibonacci at `(n, b, q) = (10, 14, 19)`) was registered via `REGISTER_AIR`, and all pre-upgrade registered AIR accounts remained intact:

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Stored ceiling | Devnet register CU | `REGISTER_AIR` signature (slot) | Staging close signature (slot) |
|---|---|---:|---|---|---:|---:|---|---|
| Fibonacci 1,024 (`b=14, q=19`) | `(10, 14, 19)` | 327 | `d193bdef542228e432e20c2cf20c396e63921d57f59851daec50a32899d82605` | `FZnhiQWWQVkyok3mqZpauCydz91YbS1o1t4Cx4J7q5Mt` | 581,090 | 111,820 | `5qJqYGLeRCmiGUfYyYuTSM24df5k8vzjwLEcnPbYaDwm98NHEFJv7Uwb3p9TWGh4zD1yK995GfyikbEy5tA3s9jE` (539818926) | `pwqi7YEVqkKFAQoguBdRuVacGkB787S5dQ5WyGHAwcViQHeaQkbT7X9kzy3GAHZBLxr1FCL9uLLTXRkX98ssxP5` (539818932) |

### On-chain VERIFY table (post-upgrade, ELF `00d45d06...` + caller `c9f82c93...`)

Eleven example-caller CPI verifications (`Bc6yb3WP9WeG3LaEPVYw1a9LxzLoTaD5gKxJ2MyKKdRo`, `count` incremented from `49` to `60`) plus one direct `VERIFY` transaction (`Fibonacci 1,024`) were executed on devnet, with every proof and public-input staging account closed and refunded:

| Circuit | Source | Desc (B) | Proof (B) | Devnet tx CU | Devnet verifier CU | Caller CU | Prior devnet ver / tx CU (`2d070bf8...`) | Delta vs prior (ver / tx) | Verify signature (slot) | Close signature (slot, refund) |
|---|---|---:|---:|---:|---:|---:|---|---|---|---:|
| Fibonacci 1,024 (`d193bdef...`, fresh) | `SOURCE_INLINE` | 327 | 55,652 | 484,860 | 481,053 | 3,807 | — | — | `2efW8xJ96JWYwS69KEFXZmkUu8xBkEL8gdsBbUwqn7PqP2RjQT1heNT8tMPkfpCg1m9MGq4RBonWmkssM3wiFuHM` (539819002) | `2PY5QQ9ESdfUKefyN1yu2yM4sWxzyKNUb7sy1YJKudAZxq5q8ZpQfxtUrcfRTuTiufBYpDTFohFankWUF88ukC2h` (539819009, 143,633,500) |
| Fibonacci 1,024 (`8cf34342...`) | `SOURCE_INLINE` | 327 | 58,796 | 498,775 | 494,955 | 3,820 | 494,139 / 497,959 | `+816` (+0.17%) / `+816` (+0.16%) | `4P8zTKceytAojxvejSR6a3MGtvK7cZE7J43K2CMxRrCSrqq4Vmds1CCqcJsUXhnd8db8YB5aVi1SEy19STTLM4mJ` (539819072) | `EseoqCsMZX4s9adwNEL7xhuRDpVtAbyscW59da5q3qzfRKxvxWpd4BmJsDL2YCARjSariNZEm46C8qDMJib7D2u` (539819091, 151,729,300) |
| Fibonacci 1,024 (`8cf34342...`) | Direct `VERIFY` | 327 | 58,796 | 495,011 | 494,955 | — | — | — | `3vavsxHg8uw3jFEzDKvjzf2sCBNH7g66CU9dpbU3JnU9cLidWDDm9KFyZ1eHFEixevAL41HGTZhHq4JVQie8b3PY` (539819078) | Reused Fibonacci proof staging (closed in `EseoqCsM...`) |
| Poseidon2 chain (`2644f1aa...`) | `SOURCE_INLINE` | 2,275 | 72,696 | 769,891 | 765,922 | 3,969 | 765,320 / 769,289 | `+602` (+0.08%) / `+602` (+0.08%) | `55DjJBWncWQoL8ZcEewPQVCFo4JZr9svvDv8j7oG4oB9oWHS1DZ7AwZAThEoftqYMoqyquAS5WsDRaRs3youaMmR` (539819236) | `3U15nzKBy3BBz4UpEs52xyXngPwToCrvBr9rkk1PDwDb7s2N6a8yT85i86co8doS22Yjkmjc7DG4ZrhtQbuR6p3s` (539819242, 187,521,800) |
| `allowlist` default (`de5169ad...`) | `SOURCE_BOUND_INLINE` | 2,376 | 61,548 | 816,277 | 805,305 | 10,972 | 799,681 / 810,653 | `+5,624` (+0.70%) / `+5,624` (+0.69%) | `3foLnJzvgpqCeUiMWLheHv9CqRjdWzrULroxVCe5tUrG1iSeiLqm8Cbt5uNtHk4t46Na3Kbku6DRotcrHNv4Khqi` (539819326) | `2WQ72tWq5vwjQDNiNNzpVNCXb8FgofDMqnUAEw5LsB7kmWRzUXiocKzfbJP3gForwWsNj3tWNgmvvwfybgToFx6V` (539819352, 158,815,700) |
| `allowlist` default (`de5169ad...`) | `SOURCE_BOUND_ACCOUNT` | 2,376 | 61,548 | 816,482 | 805,305 | 11,177 | 799,681 / 810,858 | `+5,624` (+0.70%) / `+5,624` (+0.69%) | `3AXgT12uQ6BctBo3RoSM6VKYerEbvYEc7JcjbMkexY57KUGkewUYGGXTu3wd7RxZxrfjApaRRiD9KfKQRLsBzcjP` (539819339) | Public closed `562DN2TJvFi4J5JUX1fyBVjRTLFt6avBGLi6jVufHfqdeMkXaNXMk6amimNz1ki2BuJ9rvELXwzrEZK66GWdarV7` (539819345, 525,300) |
| `claim` default (`ed69f4d4...`) | `SOURCE_BOUND_INLINE` | 2,761 | 64,788 | 875,233 | 864,226 | 11,007 | 863,543 / 874,550 | `+683` (+0.08%) / `+683` (+0.08%) | `2SpMMQGTy6gh1mw8RRUZtTeDRVf4Mq4KhVPBiGLQDguLtrWdrvE31tuPDbsGchrVEcXMo6LL4nh4tExrNvtUpDxy` (539819443) | `2U37UrNaTCw8NPgsHwGEv3iqAZ9dPoCNEKR3mPy2XtyUMRKY8WWM2V5YPTZsXt9aREbcVovShe3ARe2W1bciW6px` (539819483, 167,158,700) |
| `claim` default (`ed69f4d4...`) | `SOURCE_BOUND_ACCOUNT` | 2,761 | 64,788 | 875,438 | 864,226 | 11,212 | 863,543 / 874,755 | `+683` (+0.08%) / `+683` (+0.08%) | `63tZFHqiJMxaBo5PmchqdNSCghDvqabmotk9n3WnArWYkTpoTTaikFP8LVivM9ivVaAK7k4ZLqsZsia4512UbtKe` (539819456) | Public closed `5oivbKmG27XPgXE6AHREdrkJctC4sTeLzaQpU2LN7unwi2iTggntJdVknKbrweENQTZkoqCqFmeMHUM1iHFKKog` (539819462, 628,300) |
| `preimage` default (`30bfb854...`) | `SOURCE_BOUND_INLINE` | 1,452 | 61,548 | 792,048 | 781,079 | 10,969 | 780,557 / 791,526 | `+522` (+0.07%) / `+522` (+0.07%) | `3tis9wk8qtu79ZxtkF9Q3tTmBPBU7ZL5QvQfmKdCDzDBR4ZBXT7Fz91sFtS5Ch1TR4XLbqezwCq6bTbRaTxufhkW` (539819566) | `5ce425kEbraYnxFeEPR893dFacHCh1vkYzmxUgoF7pvH1WHxEeJXcaTUthpaoxqQzgwTTTWDxxCTcRxEpSS1Ey8k` (539819593, 158,815,700) |
| `preimage` default (`30bfb854...`) | `SOURCE_BOUND_ACCOUNT` | 1,452 | 61,548 | 792,253 | 781,079 | 11,174 | 780,557 / 791,731 | `+522` (+0.07%) / `+522` (+0.07%) | `2mYKVyyg4brM77KeFKadx9KLgT9eZUXcMBvRKnEDjjovCeTWrD6gH2DPVpviuqUQqkT2VN6WjwZRh4MuBKKLqQFh` (539819580) | Public closed `2cKy7m6Gs5Q294KqTBqAZmnwwoSSxBrzdhBC881Pr2d1F3QL6rwzvEAVAxW2VsVqADeDDLecurnFrppL9JYSww4W` (539819586, 525,300) |
| `range_check` default (`3293f6bc...`) | `SOURCE_BOUND_INLINE` | 3,376 | 65,184 | 877,798 | 866,804 | 10,994 | 873,486 / 884,480 | `-6,682` (-0.77%) / `-6,682` (-0.76%) | `3L1Bk4HEFM8bF18oSiiPAiEWtcrGDZyvCposHQUYZLtGUaCua6NMkBUJR13L9StNzNcaxbpy7dTGA8rwMrfUyfUg` (539819717) | `2hvM8CDCx147kPTDgzmbUQPgaLeyMtWM8uPqARp4XNbWUFRPcza7YyTuf8p3qB2i4wDR6tVJoes6GchPBh8GdHL` (539819743, 168,178,400) |
| `range_check` default (`3293f6bc...`) | `SOURCE_BOUND_ACCOUNT` | 3,376 | 65,184 | 878,003 | 866,804 | 11,199 | 873,486 / 884,685 | `-6,682` (-0.77%) / `-6,682` (-0.76%) | `5GDVzjtypTaZ4Fb2o1dTXTvUzkoS26WEktfc7CQ8i3q84kSoLeN3UhMjUqDSCNhzbpovpCpWZs8oxawwPFEST6qo` (539819730) | Public closed `29S9fCCQprrwVc5PQKahYo1wWu4Dmga76DbMARLtrqjFx7UDfLdRMcgZJNdsvV2W8T4EsRLQU1KJsdwrux24fLg3` (539819736, 545,900) |

Compute-unit comparison with ELF `2d070bf8...` + caller `e82b98ce...`:

- Caller CU is identical (`0` CU delta) on every path (`3,820`, `3,969`, `10,972`, `11,177`, `11,007`, `11,212`, `10,969`, `11,174`, `10,994`, `11,199`).
- The two verifier deltas exceeding 0.5% (`allowlist` `+5,624` CU / `+0.70%` and `range_check` `-6,682` CU / `-0.77%`) come solely from different prover seeds altering Fiat-Shamir query positions and deduplicated Merkle multiproof sibling counts: replaying the exact same proof bytes in LiteSVM against the pre-upgrade dumped ELF (`2d070bf8...`) and the upgraded ELF (`00d45d06...`) yields a `0` CU difference (`fib_1024`: `495,011` vs `495,011`; `allowlist`: `805,361` vs `805,361`; `range_check`: `866,860` vs `866,860`).

### On-chain refusals (post-upgrade, ELF `00d45d06...` + caller `c9f82c93...`)

Four refusal cases were executed on chain with preflight skipped, leaving record `Bc6yb3WP9WeG3LaEPVYw1a9LxzLoTaD5gKxJ2MyKKdRo` unchanged and refunding every staging buffer:

| Refusal case | Instruction | Error | Custom code | Devnet CU | Refusal signature (slot) | State created/changed | Staging close signature (slot, refund) |
|---|---|---|---|---:|---|---|---|
| Tampered proof bytes (1 bit flipped in staged Fibonacci proof) | `CALLER CHECK -> VERIFY` | `Parse` | `0x200` | 429,793 | `3dnjnxusKXhNUS4JErBZS1n3JPwD736YrFf8GK5WVTCvDsHXQ9MocmVWeYHbojKpYUWyS1SqrohF6bhi6HCLyEgH` (539819147) | Record unchanged | `2fADqNNEfLHR2DwvD14QAmUuK5JZFWGPsr6MJNY7iwCDbuASJijnVSqyvTMkFu5qUbgsoUmcwS6wva9MQmPYvNCR` (539819154, 151,729,300) |
| B1 unauthorized record overwrite (ephemeral 0-SOL signer targeting authority record) | `CALLER CHECK` | `MissingRequiredSignature` | — (runtime) | 1,337 | `i7wfdxoPq46whXcUwN3qe5jTzkV9H7X4WnmzGV5rmrTRKVENQnertJh8GegNuySdr5XgLabwW6SQVAAicMvpSKG` (539819084) | Record unchanged | Reused Fibonacci proof staging (closed in `EseoqCsM...`) |
| F3 `WrongBound` (`claim` proof bound to authority, other recipient passed) | `CALLER CHECK` (`SOURCE_BOUND_INLINE`) | `WrongBound` | `0x53544b07` | 8,563 | `3wuBYumnKPUm2DzakSjRjf8DgniTMT9BAYwTLxwSh83d8VeTCafGNoxFzVxWdFPSLSP8c9pq7jWvu77VcKcLb3wY` (539819468) | Record unchanged | Reused `claim` proof staging (closed in `2U37UrNa...`) |
| Tampered bound (`claim` proof for authority verified with other recipient's public input) | `CALLER CHECK -> VERIFY` | `Semantic` | `0x201` | 234,438 | `4Bbk44vwBYzpr8uATAYD3yk4cmNesLpyJA4WDpXZ2SnB5aSWSTwR8pTSTDxThJeZXBuDsj4x2SkDQArdQzWWMdvg` (539819475) | Record unchanged | Reused `claim` proof staging (closed in `2U37UrNa...`) |

### Authority balance summary (renamed-tree upgrade `ca148b7`)

- Authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` before upgrade: `10,097,463,017` lamports (`10.097463017` SOL).
- Authority after caller upgrade: `10,097,278,017` lamports (`-185,000` lamports fees; buffer rent refunded atomically).
- Authority after verifier upgrade: `10,092,128,017` lamports (`-5,150,000` lamports fees; buffer rent refunded atomically).
- Authority after fresh AIR registration, 12 VERIFY flows, 4 refusals, and all staging closes: `10,088,121,592` lamports (`10.088121592` SOL; `0` open buffers).
- Net delta: `-9,341,425` lamports (`0.009341425` SOL: upgrade fees, 1 permanent `327`-byte AIR account `FZnhiQWWQVkyok3mqZpauCydz91YbS1o1t4Cx4J7q5Mt`, and verification transaction fees; all deploy buffers and staging accounts closed and refunded in full).

## End-to-end client verification on devnet (historical, ELF `2d070bf8...`)

Run against upgraded `solmath-stark-verifier` (`2d070bf83f08f949acda4bb6ff58c10a8abaedb03a8170b0b0c637197d12c1c6`, slot 539741699) and `solmath-stark-example-caller` (`e82b98ce81b9a58236bf7affbb54df2dc5ff458db57cc1a30fd9bf16464c9426`, slot 539742154) with `solmath-stark-client` defaults (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, 0 priority fee). All proof, description, and public-input staging accounts were closed and refunded in full after each flow.

### Default masked template registrations (`A=922`, `bound_len=9`, C1 `slot_nodes[2] += 2`)

All four updated default masked template descriptions were registered once (description staging closed and refunded in full); all 13 pre-upgrade AIR accounts under `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` were verified byte-for-byte unchanged (`13 -> 17` total AIR accounts):

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Stored ceiling | Devnet register CU | LiteSVM register CU | `REGISTER_AIR` signature (slot) | Staging close signature (slot) |
|---|---|---:|---|---|---:|---:|---:|---|---|
| `allowlist` (`depth=20`, default) | `(10, 14, 19)` | 2,376 | `de5169adf9c2ae1d220297b973cb49bd553b19e3692d81d6cb1d4a617f05a068` | `4GjxM3x1FiLu49NbRd1ykVpMYMkC9R3y5iqDSZzekF1r` | 1,070,383 | 230,366 | 230,366 | `4J1s3dw92F93QF8cZDgKFQv7eKfu4ZAfXQjFk25QpdBhRzsa9G7QwHc4ZA21s2FTHpS2zCH8xLndGQB6yapXHfMp` (539743952) | `5jzr8ed16S3j85ag8Pt4QMgjwREcZKv3PCFkTV1e4uRKodLh71xQMxie3XgioSgMx9R87nLNpcLErzLa3AVCQnpE` (539743958) |
| `claim` (`depth=20`, default) | `(10, 14, 19)` | 2,761 | `ed69f4d49415217028b7ecd8d8d30d3e77f4733701cf0ec396cc3efa48ceaf5c` | `4RdDYsGYQHrko3QX7DGToMMhP9JXYnCXHNGfeHc4dgEY` | 1,139,822 | 281,180 | 282,680 | `ENQ6uaFmtfCvKjt9rBg4sNwrdYceom2vPyeXAAug1AsBZ7BpN37YnCJz3T7dmHjjDtnrQjMSmtmw8weAigrWddY` (539743980) | `2AW11WkzZULDS7MjTS32b6znuYNv3bX2W7Jb8DmDdMM7mYnAxhpDvHEBkfo4XTJ9EkKR6j71De1bjyACnLuhjajG` (539743986) |
| `preimage` (`len=10`, default) | `(10, 14, 19)` | 1,452 | `30bfb8549032978cffb115d99af93a7f493b385414b55d0a584d5b102569b06e` | `EibU195VBHKKqM6BL2TxYcmZ5GYCwLePwA74bCxV278o` | 1,045,342 | 166,402 | 167,902 | `2AuUBgHuMq4NQ9u5F7W3GWDEvrYtXtGNiLyDqwVQXYj1AcJgf4DK1sFNA8jnq3PdzbThdXam4THsmaT1pPRnvyTk` (539744008) | `3H7tAW4j4hJj3msT7CCD5jqz1zgPyR6Dvr8QvprizdabJ4agMryZoaZ9U4rsKbCm6FLyqwYzY7rT4JwK3DbjQbyJ` (539744013) |
| `range_check` (`30-bit`, default) | `(10, 14, 19)` | 3,376 | `3293f6bce22c705807b6b9e732a48bedd0bd83a9579981303105dfe951fb1390` | `253f4PhqDf29f1w6sjPdv2PVM8VRSAqxfrDByL4LLNQt` | 1,154,544 | 276,106 | 274,606 | `5nSjF2K8Bd4zFVa4HkTSWrVcSXcaFA1MTBoWghvfHw2wQBfew4JvZFvPrzFAMZJNyNrSrcyrCngowqapr1YhUpuJ` (539744036) | `34Mrs8bMwa9fkRFRJEfqPfknTuJznaBf752vF7xZUYqE6C7GXvsKZffqPbnFfdxgQiN6oKYUbQLK8hhQew3zs5NL` (539744041) |

The `0` / `-1,500` / `+1,500` CU differences against `PIN-CANDIDATE.md` LiteSVM `REGISTER_AIR` figures come solely from the PDA canonical bump search (`sol_try_find_program_address` charges `1,500` CU per bump step, and the devnet verifier program ID `JYaNbM9t...` produces different canonical bumps than the LiteSVM harness verifier ID `[0x53; 32]`).

### On-chain VERIFY table (post-upgrade, ELF `2d070bf8...` + caller `e82b98ce...`)

Every circuit below was verified through `solmath-stark-example-caller` (record `Bc6yb3WP9WeG3LaEPVYw1a9LxzLoTaD5gKxJ2MyKKdRo`, `count` incremented from `37` to `49`), checking `ASTKRES1 ‖ air_id ‖ SHA-256(public) ‖ 0x01` return data and closing every proof and public-input staging account after verification. The four updated default masked templates were each verified through both trailing-bound caller sources (`SOURCE_BOUND_INLINE` = 3 and `SOURCE_BOUND_ACCOUNT` = 4):

| Circuit | Source | Desc (B) | Proof (B) | Devnet tx CU | Devnet verifier CU | Caller CU | LiteSVM verifier CU | LiteSVM tx CU | Delta (ver / tx) | CU limit | Verify tx (B) | Verify signature (slot) | Proof close signature (slot, refund) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---|---|
| Fibonacci 1,024 (`8cf34342...`) | `SOURCE_INLINE` | 327 | 58,796 | 497,959 | 494,139 | 3,820 | 495,248 | 499,069 | `-1,109` / `-1,110` | 619,619 | 373 | `4G4FtuDjaybShmxEizWhbvDvW3eocML8sL3Qi581sMmuU8K41cgFvE452t3ff4F9TYNDahmWD44tTBZL471U3vGk` (539744283) | `48tCTm7bWowxPHjg3YW67YmxBzLx8RaoGbjR6p8b1wuhZVRkuUhyaedtKCDSNFLj1tAyvpJKzeFrQNezeBhVWGMa` (539744574, 151,729,300) |
| Poseidon2 chain (`2644f1aa...`) | `SOURCE_INLINE` | 2,275 | 72,696 | 769,289 | 765,320 | 3,969 | 758,775 | 762,946 | `+6,545` / `+6,343` | 1,009,016 | 553 | `4tZVVzQbp5chr7fdMwymdjUQHoehTCXH1sRKGD9o5uPfupUvVs3JgCQvq2Su8GPDQKBnDErQLYqHXTU44CcASDtp` (539744355) | `3ZD4wJf4eKXjJRKfKzPDzPEP9hHJMHfJ78DaGQ7Jbr1sZNiP4qfcMayVXnE4uhq7wa2HnGFvQ281LkUaZE6ZqJN5` (539744363, 187,521,800) |
| Payment V2 declared transfer (`01742ba4...`, `own0`) | `SOURCE_ACCOUNT` | 9,067 | 65,372 | 993,530 | 988,845 | 4,685 | 988,845 | 993,530 | `0` / `0` | 1,316,362 | 394 | `29jVcFuUof96G2mtjn5ro4n3ToZqU8z3xnZxbsZvwWoB1LbdxWnw6z9pSSzeugfDoRC6mJauMr7zikuaC4wYa8qG` (539744447) | `3yzWVrTCzLBgyMhRw46WUYh5FpFvgxwsSFeUuAkxxbNJy72rWzBqHG6P1ifNAed4u6gNkFKrDnGPxp2LaMUBrUew` (539744460, 168,662,500) |
| Payment V2 declared withdrawal (`01742ba4...`, `own1`) | `SOURCE_ACCOUNT` | 9,067 | 65,372 | 996,991 | 992,306 | 4,685 | 992,306 | 996,991 | `0` / `0` | 1,316,362 | 394 | `5pLvRDM5g6DFA71rBjzWzZCVBKa1tYWVBRDsH8C4qYz4Lp5dM7ZZS1nz2BXYEARPoA3DNFw8a8dnH5y2dDGaHE6d` (539744546) | `3ZDFhM6VqhBFscsEnRgLPddVBw9UrQcexZfxNMy3sb2oEyCpTtrU1duWrqjShiuZUbvLmGSUFPjNGQjx3D8LDP7d` (539744559, 168,662,500) |
| `allowlist` default (`de5169ad...`) | `SOURCE_BOUND_INLINE` | 2,376 | 61,548 | 810,653 | 799,681 | 10,972 | 800,548 | 804,415 | `-867` / `+6,238` | 1,080,383 | 438 | `4MA8vmnXkjDm28CUjfhqfVmbv4T813mPULXRa7t1eqtzCWDr9M53emwRK6E1LX5mhLBA91EupdyF9mx31LweapR4` (539744640) | `AuCGq3b1FaFSetbs6PmR8c6VrFzHeUbY4T5tPWKrMHWka9epVuoDopG4QagM17kRfzf9om34tgvKquQui5eLyEg` (539744674, 158,815,700) |
| `allowlist` default (`de5169ad...`) | `SOURCE_BOUND_ACCOUNT` | 2,376 | 61,548 | 810,858 | 799,681 | 11,177 | 800,548 | 804,415 | `-867` / `+6,443` | 1,080,383 | 395 | `4Z4Rd339TJPeP4MMk843LQQzg2DY2sV6xCEB7nF2kgMabKDSEWCbF7a6NQxxhViqjeQREbYB8JDXZJb37Tc4X8X2` (539744660) | Public closed `3qjc91ed25LJWPWzZnaDDYkE6i5KAUC8eoKLjAFGYurnRm3RysJ1GzciaGf63RM2BCXs8uwjdyRcuS6Xn6pugKJn` (539744667, 525,300) |
| `claim` default (`ed69f4d4...`) | `SOURCE_BOUND_INLINE` | 2,761 | 64,788 | 874,550 | 863,543 | 11,007 | 863,823 | 867,725 | `-280` / `+6,825` | 1,149,822 | 478 | `3Cosg2NV3wGkqsMckBvQAfQhdrTydXTzvkoyaAWYew94WjiMEhUht5YUY9fMAVYh3Pyr6g3X9VTvEKGKVyYmsqBF` (539744742) | `32YMUZpkeq6iogo54vgkRQB79sBuAx8AcfrTddYiBgnhzGSh5XyCtdQAM9Kw6fDw7uwVBtaYe3VLyBgT58Yoo7qV` (539744791, 167,158,700) |
| `claim` default (`ed69f4d4...`) | `SOURCE_BOUND_ACCOUNT` | 2,761 | 64,788 | 874,755 | 863,543 | 11,212 | 863,823 | 867,725 | `-280` / `+7,030` | 1,149,822 | 395 | `2FLHSsWoBrFbmfbZF6RYWbBamSWcP1SjT167JqPxTKPzwwZffc2PbvG93JYPwsEkafjBbaxfMJ95TXGB54GsMZ1j` (539744762) | Public closed `U28s1udCB4dt3ReiynKA3trqyEez6rNSSadmZGd53TXXkYF62X89NaP91ahFBprJynyhwTP61hAP9x8L17GAsns` (539744769, 628,300) |
| `preimage` default (`30bfb854...`) | `SOURCE_BOUND_INLINE` | 1,452 | 61,548 | 791,526 | 780,557 | 10,969 | 780,069 | 783,933 | `+488` / `+7,593` | 1,055,342 | 438 | `3yFR5mV4VR1uUQb6vraQSkM1svRYqSr6D943TkuHYvYkrhaEoVNTedYASRUYYDgPHhAfXQdiDkfLv1hFJtKNLmmR` (539744859) | `3zWZ7x9RZUG3sbrRRJ3PP9pnJGoXt3KtmBawrKGTBWB5tokUvbkzjRh5NkGKzvkwCrnhMDtNVh6d6igWD2Em7J3Y` (539744892, 158,815,700) |
| `preimage` default (`30bfb854...`) | `SOURCE_BOUND_ACCOUNT` | 1,452 | 61,548 | 791,731 | 780,557 | 11,174 | 780,069 | 783,933 | `+488` / `+7,798` | 1,055,342 | 395 | `54j8EZRg2cGpEe3Va1qaovSxh8WTwA2QBYbxi3HNv6XZ1z7TJQSVhaPM3mhmdNNaS7xmK5Pk2WnQqrawQitYvcKs` (539744879) | Public closed `nXWmsJRUbyx4iABqwCSPn4twUYbi5AkbZkyndax5LaV4gqXbMTUUSemWLNtERRQkyeabXtU2H46UErYi3enViNs` (539744884, 525,300) |
| `range_check` default (`3293f6bc...`) | `SOURCE_BOUND_INLINE` | 3,376 | 65,184 | 884,480 | 873,486 | 10,994 | 868,081 | 871,970 | `+5,405` / `+12,510` | 1,164,544 | 446 | `2311afo42xVrScGssbPSuycTH39LtKD67V4jyyQQWPdvFK5RwLG5D3Hp96LiqspK3SCXxchJbzjN1df94PRjZNio` (539744960) | `5vW2MU78V444CeW9cUpr3wGEhyHEk3vJ7uguvZ2BnabQApbR4c9HBMY77Gj52DKNKRn2ZUMR8jpdmnj4ouA1hAJD` (539744995, 168,178,400) |
| `range_check` default (`3293f6bc...`) | `SOURCE_BOUND_ACCOUNT` | 3,376 | 65,184 | 884,685 | 873,486 | 11,199 | 868,081 | 871,970 | `+5,405` / `+12,715` | 1,164,544 | 395 | `3f3XKTgzVLQeHsxh29zhVLk8A92XVEy9h4uagU9mHg1qydnH1k8KMoESxdqiAgFnkZfngqpmpFMP72iPdquBsx78` (539744980) | Public closed `2ANBnrri8XRQar8z6aEpaaXoMoFYf7nX6p3NwxWsY9iSiihsvd12LLikf7uao3mxxxvky2PjB2yZbPmjhzvA1gxi` (539744988, 545,900) |

Comparison with `crates/solmath-stark/PIN-CANDIDATE.md` LiteSVM figures:

- Identical proof bytes and caller path (`payment_own0` and `payment_own1`): exact **`0` CU** difference in both inner verifier CU (`988,845` and `992,306`) and total transaction CU (`993,530` and `996,991`), confirming devnet `solana-core 4.5.2` and LiteSVM (`Agave 4.2.1`) meter sBPF v3 identically.
- Verifier CU deltas on `fib` (`-1,109`), `chain` (`+6,545`), `allowlist` (`-867`), `claim` (`-280`), `preimage` (`+488`), and `range_check` (`+5,405`): proof-specific Fiat-Shamir query positions (different prover seeds for `fib`/`chain` and authority pubkey bound recipient vs `[0x41..0x44; 32]` in `templates.rs`) vary the deduplicated Merkle multiproof sibling count; every measurement remains `115k–281k` CU below its static ceiling.
- Caller CU deltas: `PIN-CANDIDATE.md` section 4.2 measured the four templates with unbounded `SOURCE_INLINE` (`3,864–3,902` caller CU). On devnet, `SOURCE_BOUND_INLINE` uses `10,969–11,007` caller CU (`~+7,100` CU for `check_trailing_bound_bytes32` limb decoding and the 6th recipient account) and `SOURCE_BOUND_ACCOUNT` uses `11,174–11,212` caller CU (`+205` CU for the 7th account borrow and aliasing check). On `chain`, `matrix.rs` used `SOURCE_ACCOUNT` (`4,171` caller CU) whereas `solmath-stark-client` used `SOURCE_INLINE` (`3,969` caller CU, `-202` CU).

### On-chain refusals (post-upgrade, ELF `2d070bf8...` + caller `e82b98ce...`)

Six refusal cases were executed on chain with preflight skipped so the upgraded verifier and caller executed and rejected each transaction, creating no invalid AIR account, leaving record `Bc6yb3WP9WeG3LaEPVYw1a9LxzLoTaD5gKxJ2MyKKdRo` unchanged, and refunding every staging buffer:

| Refusal case | Instruction | Error | Custom code | Devnet CU | Refusal signature (slot) | State created/changed | Staging close signature (slot, refund) |
|---|---|---|---|---:|---|---|---|
| S12 `ScopeDomains` (opening domain collides with Merkle parent) | `REGISTER_AIR` | `ScopeDomains` | `0x127` | 15,235 | `j587UKHBGhbtAm5V6mT4CdhR1hFo7eRsgD2k28Q4NkBw4PUozhjquLz3rvTGD87AmGCmSvNMy1PMWjivdhghwFU` (539745015) | No AIR | `3g2okDGTQXZyBVF4QSQuHinELKWLSMXat4t2np3uqfixAd3qeubqVBEScghGApmPeQQTn2r53JrYzpxje6UPtiUs` (539745022, 1,194,800) |
| B1 unauthorized record overwrite (ephemeral 0-SOL signer targeting authority record) | `CALLER CHECK` | `MissingRequiredSignature` | — (runtime) | 1,337 | `3ogzxadjGYVaDNeReFpiCYuK7DSBtexGLipxeC8eLzkL2czvcQJ5KTVM4wgtAGM7MUGfG6AdyjvxTnQoNkNaYowD` (539744565) | Record unchanged | Reused Fibonacci proof staging (closed in `48tCTm7b...`) |
| B3 `> 10,239`-byte public input (`10,412` B: 3 base + 520 ext) | `REGISTER_AIR` | `PublicTypes` | `0x108` | 30,331 | `2nEEuov77jUck3Rk8f3z3RwT9QJkxUtnV3hVZ2RGU2eyu7xKCCGB38aha3piULqtCr9JJ3s4eK8WZiUfvRUWFGxH` (539745259) | No AIR | `2hAoi2VjPmZmECSShwMTCvxrRq9phUsqdQstTRfsuLiHJiuoSwHVrC2FZbqtECJZ4anEFEMtorZPmX8dqsk92sut` (539745278, 2,510,625) |
| F3 `WrongBound` (`claim` proof bound to authority, other recipient passed) | `CALLER CHECK` (`SOURCE_BOUND_INLINE`) | `WrongBound` | `0x53544b07` | 8,563 | `uPw2qVHxpfFkYbx5ADPyNdkufHcp75wr5iPmyUxJwBQyAn47eqyy7goNE6SaUizXiNSwDaom5G1rNR4CJsKuNpf` (539744776) | Record unchanged | Reused `claim` proof staging (closed in `32YMUZpk...`) |
| Tampered bound (`claim` proof for authority verified with other recipient's public input) | `CALLER CHECK -> VERIFY` | `Semantic` | `0x201` | 234,436 | `jBo9Jkr4B4YcBmoiGAwVse3fhVsYwBPWr9fuZs4Xm2cCGvHNkjJ6HVyJ2oTLhb4qCuV4DcMna17gbstc2KohDdH` (539744783) | Record unchanged | Reused `claim` proof staging (closed in `32YMUZpk...`) |
| `fits128` registration test (`small` fixture from `fits128-vectors.tsv`, `326` B, ID `05356fbe...`) | `REGISTER_AIR` | `Security` | `0x118` | 98,791 | `PBYQxZCdDSqv2c3g7331qWzN3yqHJFSSbZoCpBh8zCmx1HRXyQmN2P6coY4oEKBPVWaKdCNzfNz4dWhATH93dKK` (539745299) | No AIR | `51eo3yupfDYp1jXnfwWiPdWeUCA7aR5cw6fr1YMV7GB2oCySRuocCiLAiKNvCejqhihcNg5XUoT6qZx1Lyw6FddN` (539745318, 1,169,050) |

Note on error codes (`crates/solmath-stark-air/src/air.rs`, `ERR_REGISTER_BASE = 0x100` in `programs/solmath-stark-verifier/src/layout.rs:114` mapped via `ERR_REGISTER_BASE + e as u32` in `programs/solmath-stark-verifier/src/lib.rs:247`): `Error::PublicTypes` is variant 8 (`0x108`), `Error::Security` is variant 24 (`0x118`), and `Error::ScopeDomains` is variant 39 (`0x127`). For the B3 refusal (`fib_air(10, 13, 21, true)` plus `520` trailing `PUB_EXT` entries, `523` publics, `10,412` B public-input buffer, `847` B description), all checks in `validate` (`n_pub = 523 <= 4,096`, `PUB_EXT` ordered last, ceiling, and S12) pass, so the transaction reached and was refused by the `public_buffer_len(&air) > MAX_PUBLIC_INPUT_BYTES` (`10,239` B) cap in `crates/solmath-stark-air/src/register.rs:29` before `scope`/`config_ok128`.

### Authority balance summary (pin2 upgrade)

- Authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t` before upgrade: `10,178,875,492` lamports (`10.178875492` SOL).
- Authority after verifier upgrade: `10,139,842,292` lamports.
- Authority after caller extend, 3-account record migration, and caller upgrade: `10,128,165,492` lamports.
- Authority after 4 default template AIR registrations: `10,100,408,017` lamports.
- Authority after all 12 VERIFY flows, 6 refusals, and staging closes: `10,097,463,017` lamports (`10.097463017` SOL).
- Net upgrade delta: `-81,412,475` lamports (`0.081412475` SOL: verifier +13,376 B rent, caller +4,328 B net rent, 3 × 32 B record rent top-ups, 4 permanent template AIR accounts, and transaction fees; all temporary deploy buffers and staging accounts closed and refunded in full).

## End-to-end client verification on devnet (historical, ELF `a17cab7e...`)

Run with `solmath-stark-client` using default options (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, pre-send simulation on for honest flows, proof-account hash check on, 0 priority fee). All proof, description, and public-input staging accounts were closed and refunded in full after each flow.

### Payment V2 with author-declared mask layout (`FLAG_DECLARED = 32`)

The payment AIR with its declared mask coefficient positions `[(4, 2, 8), (60, 2, 2)]` and 12-word inactive boundary dictionary (`9,067` bytes, static `VERIFY` ceiling `1,306,362` CU) was registered once (`23,841,925` lamports AIR rent, description staging closed in `QwxqQVDM56oqFeA6WcF1SkU5gpbtYu8nrRRhFwZBqZ3dzyFu1fxpxTz3hUmNUqJqHnbCqmv7PeaFngi8NdFxjwd` at slot 539589972), then verified end to end through `solmath-stark-example-caller` on one masked transfer proof and one masked withdrawal proof (each 1,216-byte public input staged automatically in a temporary `aspis-upload` account and closed after verification, 4 setup/teardown txs):

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register CU (`REGISTER_AIR` sig, slot) | Proof (B) | Devnet verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Close signature (slot) | Proof rent refunded |
|---|---|---:|---|---|---|---:|---:|---:|---:|---|---|---:|
| Payment V2 declared transfer (fee 0) | `(10, 13, 21)` | 9,067 | `01742ba47002e98d0dc0879b7c82b09210f41c557a2685493eab1445a975737f` | `H5waQGnrb2QGt2Twkdf7nvXgCboePGeQ2YUfR7bjC55P` | 805,446 (`3FcRdWHrjB8Pg4VLnRnS1boBDs8VB1VaCrccv5SHND3syaV1triDPSxgTA9M4NRKanaGBwXMAmZjTzs7Dp21ywUt`, 539589966) | 65,372 | 1,093,471 | 1,316,362 | 393 | `2jwNPGEnf82eSnxJb9SGhn1k4Xb44iV9etg66vmk3VZJ3ejtSq2Fo8dzC9MSD9SBTWMg8dWtmi2tqkZF2pMgGvA9` (539590066) | `3AEJR3UAxL1RysoojD2uYxspnFuYLjBrj9CsFMEgfAVCbwSYsH6TuQynvNdQNvR6obteWGv1vozqV6kTudKB6XhM` (539590079) | 168,662,500 |
| Payment V2 declared withdrawal (fee 37) | `(10, 13, 21)` | 9,067 | `01742ba47002e98d0dc0879b7c82b09210f41c557a2685493eab1445a975737f` | `H5waQGnrb2QGt2Twkdf7nvXgCboePGeQ2YUfR7bjC55P` | 0 (existing account) | 65,372 | 1,095,511 | 1,316,362 | 393 | `F41ya7AXzEjcoAQGKW3LFjQJ9KciUZHWc9VjakNVX3VVCwR9hZyVjgAPWMdHVJUMFdgU7t1ac5BGBExonRCbsyB` (539590173) | `4BKQzvQxD9ERAPBTNPWsVPia5PJjn8yHbrWBnWTBMa96nvenVSizU8xP3Hxpv9rDUxXQYUkhe2nCcQR9SNpbKxPy` (539590188) | 168,662,500 |

### Regression: all 11 pre-upgrade registered circuits re-verified unchanged

All six pre-upgrade headline AIR accounts (three v1 accounts from initial deployment and three v2 accounts from the v2 upgrade) and all five active-row AIR accounts from the previous upgrade remained intact (`register_air` sent 0 transactions) and verified fresh proofs unchanged through `solmath-stark-example-caller` on ELF `a17cab7e...`:

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register txs | Proof (B) | Devnet verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Close signature (slot) | Proof rent refunded |
|---|---|---:|---|---|---:|---:|---:|---:|---:|---|---|---:|
| Fibonacci 1,024 | `(10, 13, 21)` | 327 | `8cf3434275bf97e609d46f6d3320ff79ea1a0543e0e9cb14c1e4aa9ddf659f06` | `5etQRsNQHCMcyAxhbv1F8iJNdxkQQz8h7Cm3Lq6c69b` | 0 | 58,796 | 543,775 | 619,619 | 372 | `5jK2bCt3JztbB4HuNSAmhja45gS9LexmVfCuCo2rHkBR6XjY1BtB1XZ8254KNdxPhhRmrsRLmN3b3DQ3q2xdVV4c` (539590247) | `xNvfXJ3mbEru82TiwkgWJzoMUeS8YmmQme5U4XSwJ8hevZXFumG9JYzw3sksiRQRzAzgMJwWz44gqVYbyCjKTqw` (539590255) | 151,729,300 |
| Fibonacci 4,096 | `(12, 13, 21)` | 328 | `ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b` | `4YMcD78TF3M1HXHLvxnqpytRtRLBDEns2KLNAetWg4Yo` | 0 | 71,648 | 704,031 | 773,364 | 372 | `2SFmQBqFssYYFrj4i6mCYmWGGoKzeS4SAXizN99RhjYeV82Cjrwxzsc5VKpM3XxfKDoC7kBtutaRrgDLceGeZ1og` (539590321) | `5tRxRLtFaaHeim6oqB8EkQgmoztVZtep6qvtWzpcf7oyHj5knKZSP6RZs5vnPR9wxcmt8ZHvKpvFszS1mE2h3HPU` (539590329) | 184,823,200 |
| Poseidon2 chain | `(10, 13, 21)` | 2,275 | `2644f1aaace1e4a7de93c573391d32f2b3af59e2976cd60a6942438d029bd423` | `Fjx5qG45oGRspQAw2uTkyBALxMJiUM8fVcWh2XrPDe7` | 0 | 72,696 | 848,577 | 1,009,016 | 552 | `4e3nQViPxG18eJcY6sXGdYrssJMbxAYBkLLNH74f1ivD9krPpkhPvGXkWiFb5ZHroyey2WZBETkfyDVBy45EP64i` (539590397) | `5nj4qmjEgTLj6CJggaTBmj8K2TbgwykNFsiVrvLqirnokrLV6yY2k9pBMkrWnxJHwwK1Q9Ti2aQDZhvA1NLaN5Xw` (539590406) | 187,521,800 |
| Payment V2 (zero weights) | `(10, 13, 21)` | 8,967 | `b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08` | `86MUzh3XTeGh9jV2sdKkeC7Z3bHYLDv6T4zCwraYwFzw` | 0 | 65,372 | 1,053,991 | 1,193,937 | 393 | `5D8ukVJXicuR9ksvzoBLzLjDf14WutKTDfnhYBpi1EPEz4HK7MfUcAnfmV5YZNCcpE4zKCGM3pmuGkBHENUaUBHU` (539590514) | `5Rrvwn6StstUaDPuW42W5m74VcWjKGr7J6grbqXvTEuZDkUZxzGSSW92njGayxQtcxe3euPTyeGPZbcfqkHwgTmn` (539590529) | 168,662,500 |
| Masked Fibonacci (prefix `A=512`) | `(10, 13, 21)` | 327 | `d755afa7c345917da800a5ad78ec7996e39cd89a7873a695f63c485a801c0113` | `A2BU5xeMgEDLe3urieA5HPh1o4Qoq3pLapzJu51f9P6k` | 0 | 60,576 | 608,590 | 724,837 | 372 | `QecosCSP6BUxHg9fmhBeawEULi2n1cpjjyKxbizzJQVACDVcrwvDD6sZeP9XDgh9WHVQmu9TZAhcbwzaptJf1q3` (539590588) | `ESAQgiiywKncEXqcioHLNTxafKhqaogqNyrpEZbzF8zHurrDvP5RogsTyYMoRSAEXckzkQKUXNL2Fv3TjFcPmXs` (539590596) | 156,312,800 |
| Masked allowlist (`depth=20`, prefix `A=512`) | `(10, 14, 19)` | 3,277 | `b0c3023c7ec293cafb38274a2431e3233429788d5ca4479c95f1c5d1f1907922` | `32tqCTnTR7jprJhUf3Hz33RRUHfZDFnGGiPH4zBTTDBu` | 0 | 61,284 | 942,353 | 1,097,201 | 400 | `3jmTUJA1VD11rfa1MeDN5LwGVKVkUM6oSePKvB9vRdoRa8dAgBM3z3pEE6KCVzVL3rKwSvyr4G2ogunGXJfB3Ytm` (539590666) | `3qqa1j2iKVPGGmEx5aLRHgncttJe4B3bqvjfQkjDMT9ft5P1b5mhUtGD4KYRU2FX9AcFd8n1wC64rDy19AA57wQo` (539590674) | 158,135,900 |
| `allowlist` (`depth=20`, interval `A=922`) | `(10, 14, 19)` | 2,367 | `3ba9a79ed78ec216c41424852e7ecc651fe20c35fc36c73d9f23c132f20bd1f8` | `Hs9HT7MNBbZAtAAv91qF6N2W287XQv5L23xY2L7ZggZu` | 0 | 61,484 | 921,988 | 1,079,716 | 400 | `3yqpMXxUWUBcrgHoKZsdMCcpGKsG2U7eeNngvWnMfP2MZ6eDtyCTHbhVPDx15Dwxhn9iZzfB9JEVkYsgqT9dKtG` (539590742) | `oAByPNDsmzbXbKJUEwbFvqRWrW7azYxCDmw4HEJEz18RBaPXM6YdTiHJcujpiEpWEMP18oWqmSrgh9PHBFCBgPL` (539590751) | 158,650,900 |
| `claim` (`depth=20`, interval `A=922`) | `(10, 14, 19)` | 2,761 | `8c23c3328b98012ded93e369ea31cc1426c9fa3b670da3be73aff86491634471` | `Gp1DxVoYKBsbVAFoLaBh51EHh8SsyrdhvXu8TVf394N5` | 0 | 64,724 | 996,834 | 1,149,410 | 476 | `32eGNAPtbpnTF5MWgupvCY7mfzV63cEpjeqkSUppQWtubyW8qyr4V3VxCgFKSm34pdm68CUhX162dj3BFLgSRHBJ` (539590829) | `3hC7ZmwbmYsmqd2n2NNZv1cXoXke1Yz2GSSQk9Wg4mYjbKE6o5WWDwViypqWMKVWU33JRJ1PRT1UZfPca2zSozkh` (539590838) | 166,993,900 |
| Fibonacci (129 logical rows, `N=256`, `A=163`) | `(8, 15, 18)` | 421 | `a94209fcebbf44313cae0bfdc5bb70eacd2c75ef7b748ade664e3468efa9f412` | `8MnuJ7xNM665XNurZ1NnmoPz3A6aBPzpML7skL6rEPcC` | 0 | 41,596 | 477,932 | 535,117 | 372 | `2vynW81wMy1Je6d4owtubhv9cPGihbTVoQKqZUfzbc8u99C6L1nofsBR8B21QUC8BEh2KgqywVNutQv9FJAjQPps` (539590902) | `2GfJWkV6gfTwnPLtrKTZx8NSFtypZYHcK6VZMourT4KfunUG7UAPVoE51keK53dEZbxZxf7aoxpVsyYLEV87EK22` (539590909) | 107,439,300 |
| Fibonacci (900 logical rows, `N=1,024`, `A=922`) | `(10, 14, 19)` | 440 | `f4a09285c5666ec9bfc081812f625f550cb3c199abc36361f82d66c80f330171` | `GaJ2DcYZLiuN57wLaYobHSUH8XbDfugakntNPbhiNb6x` | 0 | 48,184 | 576,834 | 644,246 | 372 | `3istPQ248aYVaLoRE3GGQx85paHFdEmK57u3DiFJbfdeWMivYKdsu4uPbJzj3XLWrAmRugivuncBR9PyhJsn6dXK` (539590969) | `2AJ81GpffX2rqjJbaRc7e4Lm85eQGXtjM8xdtP6XMqf5X2NFpG8E7CzauKD6uJQ4aFeyCC45c8yHdjVeR7HTKSCH` (539590977) | 124,403,400 |
| Fibonacci 512 (run layout `[0,512) ∪ [528,936)`) | `(10, 14, 19)` | 341 | `635d218bde513a3f3903a2d3afedb96bf8b6eac2a9b5a2775990ce62f3019f8a` | `AE3boA3Tr5mDVJ5u61rkfJnChphF9sqwWqqmJBKpw5aR` | 0 | 48,184 | 574,968 | 647,628 | 372 | `28z6L2ajRKxZqjrhMZjS518FoY5hLYDLKr9638dmmYpSC8c23ixcbVbuzxzcxe4Tx4jziHHUAHto4mgzDWoYAyNL` (539591044) | `45GxWEz2LkLXJvxunEmtoMMHAjyxJLUurjdhrmKETXvkqcD52yKDGT1tj8dbYYgUqQPzedcrSQu9mTAfhDuJpEZK` (539591052) | 124,403,400 |

### On-chain refusals (post-upgrade, ELF `a17cab7e...`)

Six refusal cases were executed on chain with preflight skipped so the upgraded verifier executed and rejected each transaction, creating no invalid AIR account and refunding every staging buffer:

| Refusal case | Instruction | Error | Custom code | Devnet CU | Refusal signature (slot) | AIR created | Staging close signature (slot, refund) |
|---|---|---|---|---:|---|---|---|
| Declared layout: two coefficients in same cell (cell 0 duplicated) | `REGISTER_AIR` | `Masking` | `0x125` | 25,133 | `5matw4UEjN9aUgg7gjaUE7evpKALXaNa4HhwYBkXDmyKsjb2BUVRFLh2AWuqwHE26G1AFCeAfrbdL2ne1NkmNjqQ` (539591079) | No | `3VR4ixdps7XNrQFvNUeuDr4ceEbSwmhQ77nb891DfhDnqfo8xCWpgQiKMQc15TAAoB1vQReExVza97xNyfPxEqj6` (539591085, 25,093,375) |
| Declared layout: position outside mask column (`j = 1024 >= N`) | `REGISTER_AIR` | `Masking` | `0x125` | 25,470 | `66jeS4TgpDZwo7m5SASrky58Fp2Jf4Jj84HBZ24Aq4a7dpV4JuqXaMfFeKhtFJ96WaP2Qa9ezJXFmQ8XTe3kNcCn` (539591112) | No | `5JYNCR8FE7skBNmKvmYMGT3XdKUri2Nxi4wpNGAMEaK9kFzpEedXghLotBm4t3AitmQXvkMWEsrTXvfXrgJRtex9` (539591119, 25,093,375) |
| Declared layout: bytecode reads mask column (`LDCOL col = 29`) | `REGISTER_AIR` | `Masking` | `0x125` | 96,783 | `24F2vyJsaNEbAGCr8D3HdcqRGjLrB9vdWwVEV4EPoRwRKibH5gaewBsX1EoJtpQJw2J6mMncimpfrdEF3RqHAGj5` (539591145) | No | `2siVaqhW9zeTiiEygFYF4TsEBtVqUzHnUjFbWTYoRs634XEdQqJcWg1BgP3ttbfS4cfCGkKLa9nGFTVKEfyUdrps` (539591152, 23,692,575) |
| Aliased LogUp helper columns (S9) | `REGISTER_AIR` | `ScopeHelperAlias` | `0x126` | 227,209 | `62imDweSPJBuibyYB2MAJAfxBn41M361cy8JjXovBTc5pjRdGEqfg3qLn9isqAHGCGkwTDgtsXGXhcXSaeFCqFLE` (539591171) | No | `2eNtXe92KWBvuQYeVpfFf52HHe4UbcYZyMjP9e9WdWGCv4ahZuJ3F4ocvWUQcrnPR9Q1GFEkQmefAyqyV6SKULYT` (539591178, 7,439,175) |
| Unpaired layout flag (`FLAG_INTERVAL` without `FLAG_PREFIX`) | `REGISTER_AIR` | `Reserved` | `0x104` | 13,393 | `5EzcP3KNWuqHYc7uR7EfwuoiKVsqMDkmQz4wm9ABFKuNDj377xHadnruSDmY4RERS8FB7nAcMiZLRnWs72Wu9ob3` (539591198) | No | `4c4Q2vb2kjRrBiVrDM13apJae24kUQEE5kgBy5WvZvRs3T5dQjdG1eSj1VJDoN6oieEsXcjG7bLVCBarZZeCWp1G` (539591204, 1,413,675) |
| Tampered active-row count (`A=163` proof vs `A=161` AIR `3CkhCzhYmj7t2C4EhBawwYfPVjF8QnLQTnXPEN6cT1Pv`) | `VERIFY` | `Semantic` | `0x201` | 62,772 | `4duSdL4d3jpYNGf3Jb9nr7wo5kzuz8hLL9fqf71Hcgn3Xa7b8KRuN5MwX8dv6rxBYyzo1ovK3mME5mGkLPk335KS` (539591252) | — | `5A8LdQB6nThCLVjMWecXYq5NxFNGruxKiTA6w1Y5qw2PqsX7Jq5rm8JEwmWtmfoseYfE4TYu5T1gvxSQCUxXAnkL` (539591260, 107,439,300) |

## End-to-end client verification on devnet (historical, ELF `65ee3d8c...`)

Run with `solmath-stark-client` using default options (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, pre-send simulation on for honest flows, proof-account hash check on, 0 priority fee). All proof, description, and public-input staging accounts were closed and refunded in full after each flow.

### Pre-upgrade registered circuits re-verified unchanged

All six AIR accounts registered prior to the upgrade (three v1 accounts from initial deployment and three v2 accounts from the previous upgrade) remained intact (`register_air` sent 0 transactions) and verified fresh proofs unchanged through `solmath-stark-example-caller` on the upgraded verifier, confirming full backward compatibility of pre-upgrade registered descriptions:

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register txs | Proof (B) | Devnet verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Close signature (slot) | Proof rent refunded |
|---|---|---:|---|---|---:|---:|---:|---:|---:|---|---|---:|
| Fibonacci 1,024 | `(10, 13, 21)` | 327 | `8cf3434275bf97e609d46f6d3320ff79ea1a0543e0e9cb14c1e4aa9ddf659f06` | `5etQRsNQHCMcyAxhbv1F8iJNdxkQQz8h7Cm3Lq6c69b` | 0 | 58,796 | 543,405 | 619,619 | 372 | `4RZeeqWUrj7nBJS3ixTMgVoCNQTijLu3kYsJdboBhPaNUj9duK9TUCKEBmRbcqy5Fpb49ktEAd7JTCpiknwgUYRD` (539572181) | `2PVF1n1ZHRnGXHPqMFHKxv85mqhYewqz7H6EpDG2nZMbmugzqzkLjLSqrb3omBmdJxCpon67qAfzHmeWsUKdv7xk` (539572189) | 151,729,300 |
| Fibonacci 4,096 | `(12, 13, 21)` | 328 | `ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b` | `4YMcD78TF3M1HXHLvxnqpytRtRLBDEns2KLNAetWg4Yo` | 0 | 71,648 | 704,721 | 773,364 | 372 | `2A3X8H5T3KfojiK4gzRrULec3PCdJVekY1oj6jnae8N48DvUVaKdqoXjvQ9gz81Yt78akm9aX7jUaT2BRHbP4VTM` (539572262) | `3kUDdBhwVE6qvVypn7qCh238gZgzWB7matise7eQiwhaMzwJ8SySkh6rk9xEPJsA95fbuJYTQjZdcqmtQeKxdxAo` (539572271) | 184,823,200 |
| Poseidon2 chain | `(10, 13, 21)` | 2,275 | `2644f1aaace1e4a7de93c573391d32f2b3af59e2976cd60a6942438d029bd423` | `Fjx5qG45oGRspQAw2uTkyBALxMJiUM8fVcWh2XrPDe7` | 0 | 72,696 | 850,190 | 1,009,016 | 552 | `27TtUqoXGaaeDeJtfku2LiciqpZ6W46mAA1acu1oe9wgaNmsTysf9PEQaMFng3VECuSoCuo88HE86jpsezvwJFhL` (539572344) | `5YBH7BMFTeLmzS6tVseecKL4wD6kQ5JdEQ3M4DTotBkyCWWF68vkBNPABkX3XsZnNzUQaH6ojgZ5yK3q8iQ5q6o1` (539572353) | 187,521,800 |
| Payment V2 | `(10, 13, 21)` | 8,967 | `b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08` | `86MUzh3XTeGh9jV2sdKkeC7Z3bHYLDv6T4zCwraYwFzw` | 0 | 65,372 | 1,054,119 | 1,193,937 | 393 | `55AvpQ8evcmWdQDNXgYaR3tdSMQqbjfQ29yM8JuSfQFNWHgwTUh814rAreM7miqof45iF4D5jouocdc5fngmyHfC` (539572448) | `2mWxa2Dqsg2V5w3yiZQkHrfAy7PDXv1pxAGCETFHWZd4r1nFwnaXsprGcjVn6XXQz4NDWTXeJHdgNw5nysUEaShY` (539572462) | 168,662,500 |
| Masked Fibonacci (prefix `A=512`) | `(10, 13, 21)` | 327 | `d755afa7c345917da800a5ad78ec7996e39cd89a7873a695f63c485a801c0113` | `A2BU5xeMgEDLe3urieA5HPh1o4Qoq3pLapzJu51f9P6k` | 0 | 60,576 | 608,302 | 724,837 | 372 | `3WvUo9pcVQVVaSi23gEPCur7tEPE7aP4zLT2nkT9sUxdwYozT3nmZNbUewSELmDZkuvuEJWuApPTjxEWs5Pc4uBK` (539572528) | `3XmJdyhbpNo57ZY3KhNMFKsrxmXUJokrjbGPXEJHmhBizMv6F6YBQFeFqXGrSfSrnLiDWFtSXQtETSuGJGgtczpH` (539572537) | 156,312,800 |
| Masked allowlist (`depth=20`, prefix `A=512`) | `(10, 14, 19)` | 3,277 | `b0c3023c7ec293cafb38274a2431e3233429788d5ca4479c95f1c5d1f1907922` | `32tqCTnTR7jprJhUf3Hz33RRUHfZDFnGGiPH4zBTTDBu` | 0 | 61,284 | 939,991 | 1,097,201 | 400 | `2ARmHFFjT1cTEkwAx6WRWveohCfyiLGxHxHGsa4vVnfnVuwLgHYAVhrkWYLkqJMKrtHMG1BPHL62yFd3TB4175ve` (539572613) | `34Gh1nSoBDwrzYcdK1biBat7hkXYnqhBzvJUHac8bm3tcmmzVfWdFgWy72NmNmhPtyjVCF2Pqwnog4TJPCXKjyXg` (539572622) | 158,135,900 |

Original pre-upgrade registration signatures for the six accounts above: Fibonacci 1,024 `5PfcQtJs9D9EiZeB72vWrVdZcVjktoPXPnYtduxmSweA7sh6nToMNJrfn2XG9czaSQzU8Rh5aDUs3Rw6tMWC4dUG` (99,612 CU), Fibonacci 4,096 `aUfGSgVzsb33hND274MCCG27rDyxf35ApQEa4XotARG5WSqZVtkVpJCpiC8dFzHi7HrWyhTJ2gLV7JBpnhbRppZ` (101,241 CU), Poseidon2 chain `gEsFM7YKs9nKaYupkL5HsPKFV6xv3kkndE54JBZubZPgMtLoA3xAmmQM2E4NsskwXJx4P43PNQbdPdmcvP2imT3` (333,440 CU), Payment V2 `mVk2VKhfHaXAYKoLtMBSfbqSoKi8vdJ1bQffA4g1wnBSAxbz3UVkcQZ5xXoFxwhQGjCjZ1yrpFutTx5ee8APJsw` (802,698 CU, slot 539541040), Masked Fibonacci `4JwzARfFneWnPQZ1KXKEuiBuCkcpiQeaT47hMipb6VTBBJrHdL3Hvcqc4xiSuTyQySZoaQN3E7T7NgxmqwbMSnX2` (98,651 CU, slot 539541431), Masked allowlist prefix `2SZE6fupdq2y3zbpLLjTuzfsxeXZCBjMGn4sfvM9iykdPjPn1wD7aujFKLv8Ezd1gYAAMaiBXFVuCLWHyH5ywmZe` (317,089 CU, slot 539541548). Payment V2's 1,216-byte public input was staged automatically in a temporary `aspis-upload` account and closed after verification (4 setup/teardown txs).

### Active-row interval and run-layout circuits (newly registered and verified)

Five active-row masked circuits — the `allowlist` and `claim` templates at the new active-interval default, two circuits crossing old `N/2` thresholds (129 logical rows in `N=256`, 900 logical rows in `N=1,024`), and one two-run `FLAG_ACTIVE_RUNS` layout (`[0, 512) ∪ [528, 936)` in `N=1,024`) — were registered and verified end to end through `solmath-stark-example-caller`:

| Circuit | Layout (`N`, active, flags) | `(n, b, q, d)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register CU | `REGISTER_AIR` signature (slot) |
|---|---|---|---:|---|---|---:|---|
| `allowlist` (`depth=20`, default) | `N=1,024`, `[0, 922)`, `0xb` | `(10, 14, 19, 28)` | 2,367 | `3ba9a79ed78ec216c41424852e7ecc651fe20c35fc36c73d9f23c132f20bd1f8` | `Hs9HT7MNBbZAtAAv91qF6N2W287XQv5L23xY2L7ZggZu` | 232,504 | `5bkCXAyQtnuCcZAhG3Kv6mVoCRG1UPxyHtGFjHpoAD8zZp2AMoHr7d5vUHRgtZtamVq2EARfsUHLQ6KmgBfBCkyz` (539572651) |
| `claim` (`depth=20`, default) | `N=1,024`, `[0, 922)`, `0x9` | `(10, 14, 19, 28)` | 2,761 | `8c23c3328b98012ded93e369ea31cc1426c9fa3b670da3be73aff86491634471` | `Gp1DxVoYKBsbVAFoLaBh51EHh8SsyrdhvXu8TVf394N5` | 301,778 | `fwkWExB8XMzcxhvfWUFq9tmgFfgNePAXCXFp67ZdnJ7jqwi9iNJmtbN5u6nGpYjYNLrFJvF83PsEveXj5KydNHE` (539572868) |
| Fibonacci (129 logical rows) | `N=256`, `[0, 163)`, `0x9` | `(8, 15, 18, 11)` | 421 | `a94209fcebbf44313cae0bfdc5bb70eacd2c75ef7b748ade664e3468efa9f412` | `8MnuJ7xNM665XNurZ1NnmoPz3A6aBPzpML7skL6rEPcC` | 92,563 | `4cxYqctgYdC8c7oKKrprG4ESb8JBh1rnsHCg8i9JmaxS6oDjMaRwCRbCt2JMXbbHqRNGsajdj8Q2TM2azZQsaadE` (539572989) |
| Fibonacci (900 logical rows) | `N=1,024`, `[0, 922)`, `0x9` | `(10, 14, 19, 12)` | 440 | `f4a09285c5666ec9bfc081812f625f550cb3c199abc36361f82d66c80f330171` | `GaJ2DcYZLiuN57wLaYobHSUH8XbDfugakntNPbhiNb6x` | 104,717 | `2eBSMNX7RyAYP7MW2NtCGp7P8xxC9q5erXzJteGcNmmYJcxyXMYSmx2qD8qLyhFKHM5kjS1uRYuce8xvHcqVzPxE` (539573089) |
| Fibonacci 512 (run layout) | `N=1,024`, `[0, 512) ∪ [528, 936)`, `0x11` | `(10, 14, 19, 12)` | 341 | `635d218bde513a3f3903a2d3afedb96bf8b6eac2a9b5a2775990ce62f3019f8a` | `AE3boA3Tr5mDVJ5u61rkfJnChphF9sqwWqqmJBKpw5aR` | 98,431 | `4Uqhh9BTCk44G2WfumQL5NLfPFrvpH5MfX2LDMhMegq59f8avPyweAEn4Pkf2ZtDjPfbTyWSpa2sHncodJ32yQVc` (539573208) |

Verification transactions for the five active-row circuits above:

| Circuit | Proof (B) | Upload txs (chunks) | Devnet verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Close signature (slot) | Proof rent refunded |
|---|---:|---:|---:|---:|---:|---|---|---:|
| `allowlist` (`depth=20`, default) | 61,484 | 66 (65) | 924,098 | 1,079,716 | 400 | `5rBfkaHFwZw5kJoVryt6SCJ9m3QDh3iDzsUuxsvvBgkhEYwBXu43ntX9CRb4kChhyCiuDuZZY4jX6x17EGDjc95c` (539572831) | `3fq8L3qJR2x2hPX6fGcCwa2qc4mq8VJxkF9AT13BT2WB3me4WqpSMh1jwNxCC4TyEn91EDNBrxr8x3ReUNycRsdo` (539572840) | 158,650,900 |
| `claim` (`depth=20`, default) | 64,724 | 69 (68) | 995,722 | 1,149,410 | 476 | `nPXzz72bHHi7bc4rYjYD24iiVkJkLpRxLfUrG9Ee37cmBtHNE9SVC7KTvJKTXKqWEbBjZxio9JJuDE422YFBPBX` (539572954) | `3oV3J3xfT1Y9xwZVHvJQkDJdzJxKvFwH6oZyMdC9AnpB1TttQXbGgcYpfj2mfLQTZmU2ZQt74VhtA2wWdLkoTseJ` (539572962) | 166,993,900 |
| Fibonacci (129 logical rows, `N=256`) | 41,596 | 45 (44) | 475,833 | 535,117 | 372 | `4RgGGsTTJCtSaMMWxSxheMuepgYFaQdMYCMtLPgxaLxLLqLEHHAo24wUeoVUTECb7ebkTbd7qZMcpWWZT79cAFXt` (539573056) | `64bGXYMhnmfh3mBhxkTYqGW6rTriRdhXp4dZjXjKBRNGERSvWM815SFKz1srXWT8AvzbQ9EYSgUqm75DkQMrAACK` (539573064) | 107,439,300 |
| Fibonacci (900 logical rows, `N=1,024`) | 48,184 | 52 (51) | 576,588 | 644,246 | 372 | `4PvXH3A5bhhjM6jQ1JZo2rzA3PBFxkyjrF9tcyA4oPAyL3BiRADDi6DUN69denh1UcMtFBvvf1qRzi9uC9a7vEwn` (539573173) | `44E65tUTNmgop5LnsccUQQR2jW6kn4PCZ3BWNfudtFBxocQURGHQmvSi9BheELcSgjuoxTMy2gdbZRxV8J7x6U7h` (539573183) | 124,403,400 |
| Fibonacci 512 (run layout, `N=1,024`) | 48,184 | 52 (51) | 577,476 | 647,628 | 372 | `5t9jrrPqwNzMJTjnpaRvADPVaod4KXT1J8xSmMhuT741SRBtpUSHe42CxGpu1oFvPT2fZqSo6n4F8xobbVJAUSvV` (539573276) | `3wVieSwE1QZzdxjdcCPgQgEnartd7EZo4V9gTcehPSrFFu2kAqVwSFr3sNfGYcXoJSb1gawgPXaZz6wGKWW5NqsD` (539573284) | 124,403,400 |

### End-to-end JS SDK (`@solmath/stark`) verification on devnet

A masked `allowlist` (`depth=20`, active-row interval `A=922`, `N=1,024`, AIR ID `3ba9a79ed78ec216c41424852e7ecc651fe20c35fc36c73d9f23c132f20bd1f8`) proof was generated in WebAssembly and verified end to end via `proveAndVerify` against live devnet (`wallet-batch` signing, concurrency 8):

| Flow | Proof (B) | Devnet verify CU | Return data | Verify signature (slot) | Close signature (slot) | Proof rent refunded |
|---|---:|---:|---|---|---|---:|
| `@solmath/stark` `proveAndVerify` (`allowlist` default) | 61,484 | 923,629 | `ASTKRES1` (verdict `1`) | `44kcN1ynDkkxLjLQU7bXoFipvQjMpwNr5muYV9qmTbyyeFxMFmu5zHp8eBKda3vSL17yhrrPmP6Za97mWXaeVstZ` (539573811) | `5Qvfv79RSRc3oPqcaT5w2GjAaXiEknrE1KANVeGS3WkZLiT8eV42k3A7XwYgzYDuznUWx1joAoSf98RcitsdCZTt` (539573816) | 158,650,900 |

### On-chain refusals

Three refusal cases were executed on chain with preflight skipped so the upgraded verifier executed and rejected each transaction, creating no invalid AIR account and refunding every staging buffer:

| Refusal case | Instruction | Error | Custom code | Devnet CU | Refusal signature (slot) | AIR created | Staging close signature (slot, refund) |
|---|---|---|---|---:|---|---|---|
| Aliased LogUp helper columns (S9) | `REGISTER_AIR` | `ScopeHelperAlias` | `0x126` | 55,665 | `2FTbLwdXVnaUpAcYRsVEhhLMpEcMRUsoUkacsb7AGRQXuyAHbP1qm6f1E75G2gAdYNWJPU5h6YA6zZntbQTgJRM4` (539573514) | No | `54STVY2iQzCfZWkRXV5meqT2KBqugydYvudnGkHDewZ6urUKz8uRzAmWWjzXAAPcfqBREDgntB9xtfdAyrFd2qg5` (539573521, 1,599,075) |
| Unpaired layout flag (`FLAG_INTERVAL` without `FLAG_PREFIX`) | `REGISTER_AIR` | `Reserved` | `0x104` | 13,840 | `58yVWWmd4sqM9FQogVKwV4KMHFxjMVyLqDHshExSJovevA7MKrZYiEsTKP9HMK6tGA8F8Z9ZLAZTRYUFoaQPveGg` (539573540) | No | `4B8aWTmHyX7R5cwYxZDi4j93bMCv2ZsrsAeE8K7SCkxuu46oxtHHksMAb3QpR6LHoKuxaqDuGzSHvGVTsHhWi4Za` (539573547, 1,413,675) |
| Tampered active-row count (`A=163` proof vs `A=161` AIR `3CkhCzhYmj7t2C4EhBawwYfPVjF8QnLQTnXPEN6cT1Pv`) | `VERIFY` | `Semantic` | `0x201` | 63,217 | `3ukCmVeEUM6SCrDgrQfWKPxQjHQMM71aP19cbmPwh8QYJ1vC2yyKJx98Qdrnx5ZoATpPoNxV4d49gjpn4Vp1Y5HZ` (539573624) | — | `W33YqJzTRpjCfyBGpuUm2qPjcStVKyamhbDpK6GYP3Dv1qK75p2FTKyYCrHnbhfmb5JXDnwF7vPCKhDjWtrUBKW` (539573631, 107,439,300) |

The `A=161` twin AIR (`a8f7927fcbf924d4e8b164cbcc3d2545c1d26fb093c0e69240f091cb0d6b4610`) used for the tampered active-row count test was registered at slot 539573565 (`4dYB23vKRZyHaHHLiAi62vaLXvTnytuccuLMNVuRD3LdUUXuTMRMZVr3cRpdE3iKA1KRBemhSv1jsX87BxFx6krk`, 93,015 CU; description staging closed in `4dFAfcSXtJW7aWztj51YkALKfiHqLeJ6GBJMTZCsWWbv2gfDqVhfof7wn572fc3iV8bs5jRG8fHiQjCtk9nsokzX`).

Earlier v2 on-chain refusal receipts for rules S8–S11 (`ScopeLanes` `0x11f`, `ScopeSums` `0x120`, `ScopeSelectors` `0x121`, `DegreeSaturated` `0x122`): `4b5h4FoUijJQedg719ged5UK5DH3UfsSNEc4aTBjk1fxKZ3LW6KC95hRTDU5qFwYELqrXQRxwqeiYRmV9kwFsw6P` (slot 539540908), `5yFiMmPxzonMUG3ZPfdWfHNDaAUBoUe8FUyE1dKUieC1iCr8pUU8TZAxLKwaDBiMD6E8oxcBjQExmphcnckZ2WCk` (slot 539540941), `2s9DztfioeNFm61WsDqC3TcwdviRRnW4DyBT4X199haiX6EpCndmeVdUJXaT7jpYPTvqtPd9CfxP3UPiZYnznWsa` (slot 539540970), and `1FCLJcQCdQAqih3MAP4gjCMRt64X29c3Vdgr9BoB524wmTgP159TGyfzwC7Q7nsFAUtix6SH2z85aegGyGXVoZs` (slot 539540999).
