# aspis-stark on Solana devnet

Deployment, in-place upgrade, and end-to-end client verification of `aspis-stark-verifier` and `aspis-stark-example-caller` on Solana devnet (`EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG`, `solana-core 4.5.2`), reusing the deployed Aspis V2 staging program `aspis-upload`.

## Deployed programs

All three programs are Loader V3 upgradeable deployments under authority `CVZJcAv97von8njTJSyLVQ9X33NAKQYbEXFKnAYvst9t`, verified bit-for-bit via `solana program dump` after deployment and after the in-place v2 upgrade.

| Program | Status | Program ID | ProgramData | ELF bytes | ELF SHA-256 | Latest deploy/upgrade transaction |
|---|---|---|---:|---:|---|---|
| `aspis-stark-verifier` | Upgraded | `JYaNbM9tdQzw4bqKbfzGwu943L3FWRNGmGjhduCLn1x` | `FXv2tbXVUJTzmniavy11fpAH51HhLtrDq1t9hTZyGVPR` | 886,016 | `37d3b0dca6fc374f3130ebec914605fa6bc950f229ed49a5e208b8404452f82d` | `C97rpMnmivaXyxk26LqvjgRx73qk6rMvzHCjnKqCogSbMoWhRDXs5gfGDhQjjCMgkvNeiiHbkMXrxtvGP5SRPTx` |
| `aspis-stark-example-caller` | Upgraded | `5K3Gd8LNFLbBA2jEDhUB79utZPdwXkimE2Sa8375jEK` | `5YcapScNHy8nysiDNk4dySmsoyvttmaqFYjAiihfRP39` | 26,248 | `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df` | `5Dso3WWWuotnUVqGxCeLpQ95PRDQb6rEVgFaiRsJDC7ms7RqdRpRbGCsSXoj45eMc1VM5yjR9kLiXQvNuQZcXKgC` |
| `aspis-upload` | Reused | `6PYiup2nQ8CoYtRSYwzev4YX2t1n9ZY3wXEC7VYZx7Kk` | `D49x4vbZeAgw43GdDxbeKtxrMwbpakUN8eEmGuGr6gEM` | 19,512 | `cd59a36ca0425310b96e25a7908f2bdd6bb848af65ac9b324bcea10c7ac7071f` | Reused from Aspis V2 devnet |

The upgrade authority is kept on devnet so that deployment SOL can be recovered by closing the programs later. Because the verifier program is upgradeable on devnet, AIR-account immutability on devnet rests on that upgrade authority (an immutable production deployment sets the upgrade authority to `None`).

`aspis-upload` is reused as-is: its accounts are header-free raw buffers derived via `CreateAccountWithSeed(payer, seed, upload_program_id)` with `WRITE = 0x01` and `CLOSE = 0x02`, so staging accounts for `aspis-stark` do not collide with any other consumer.

### Initial deployment and in-place v2 upgrade history

1. **Initial v1 deployment** (slot 539474916):
   - `aspis-stark-verifier`: 775,696 B, sha256 `28892b9ca05ffa5dee5789b3d4ad3b019b2821115dd3797d1753d3e0d23a253f`, tx `2YApFbo8m1xjnED3SGywDM1LPxFrmEFAzRKSx15Azc2V8KEYiAEitZPBQvkcPuggCWtj8TAZrirz5PEw15gbaDHC`.
   - `aspis-stark-example-caller`: 26,248 B, sha256 `5b38c97a5023af5992debb183e0812c43bd1855ba68c1d220834f5a6916311df`, tx `5ZWEMePqG77zrSj9QMV9RLWZfjVpwVzJN7tMV4JTuUsXoh2AKsFU5Dt1BMGbDfsxDhtRK1TxVujzpqJv7Brew2v8`.
   - Deployment balance delta (rent rate 2,575 lamports/byte + 329,600 lamports base): 2,070,746,350 lamports (`aspis-stark-verifier` 1,998,284,975 + `aspis-stark-example-caller` 68,456,375 + fees 4,005,000).

2. **In-place v2 upgrade** (adding v2 AIR format, prefix masking, lane-packed/run-encoded schedules, S8–S11 registration enforcement):
   - `aspis-stark-verifier` ProgramData extended by 110,320 bytes (775,696 to 886,016 bytes): tx `5MJjsH3LXTCMrVGQE1VtTdHgdR8KEjHPigZovqnNwrNiHAYKca2c5qJnfsGuSsChRi5RLfumRem3yC6xcMbafzdQ` (slot 539536584), 284,079,000 lamports (284,074,000 rent + 5,000 fee).
   - `aspis-stark-example-caller` upgraded in place: 26,248 B, tx `5Dso3WWWuotnUVqGxCeLpQ95PRDQb6rEVgFaiRsJDC7ms7RqdRpRbGCsSXoj45eMc1VM5yjR9kLiXQvNuQZcXKgC` (slot 539537888), 165,000 lamports fees (buffer rent refunded atomically).
   - `aspis-stark-verifier` upgraded in place: 886,016 B, tx `C97rpMnmivaXyxk26LqvjgRx73qk6rMvzHCjnKqCogSbMoWhRDXs5gfGDhQjjCMgkvNeiiHbkMXrxtvGP5SRPTx` (slot 539538567), 4,940,000 lamports fees (buffer rent refunded atomically).
   - Both upgraded ProgramData accounts were verified bit-for-bit via `solana program dump`.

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

Current v2 build outputs:

- `aspis_stark_verifier.so`: 886,016 bytes, 0 frame overflows, largest stack frame 4,032 of 4,096 bytes (`aspis_stark::ok128::upper_le_pow2`).
- `aspis_stark_example_caller.so`: 26,248 bytes, 0 frame overflows, largest stack frame 424 of 4,096 bytes (`aspis_stark_cpi::program::invoke_verify_with_id`).

## End-to-end client verification on devnet (post-upgrade v2)

Run with `aspis-stark-client` using default options (SIMD-0385 Transaction V1, 960-byte staging chunks, concurrency 8, pre-send simulation on for honest flows, proof-account hash check on, 0 priority fee). Proofs were generated off-chain with `aspis-stark-prover` (`prove_air`, `AirRandomness::Seed`, `b = 13`, 21 queries). All staging accounts were closed and refunded in full after each flow.

### Existing v1 circuits re-verified after upgrade

All three AIR accounts registered before the upgrade remained intact (`register_air` sent 0 transactions) and verified fresh proofs through `aspis-stark-example-caller` on the upgraded verifier:

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register txs | Proof (B) | Devnet verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Net lamports |
|---|---|---:|---|---|---:|---:|---:|---:|---:|---|---:|
| Fibonacci | `(10, 13, 21)` | 327 | `8cf3434275bf97e609d46f6d3320ff79ea1a0543e0e9cb14c1e4aa9ddf659f06` | `5etQRsNQHCMcyAxhbv1F8iJNdxkQQz8h7Cm3Lq6c69b` | 0 | 58,796 | 541,526 | 619,619 | 372 | `3KYTpHgsWG8nf1V1jSo3hGnwjRaLvnWnDoyUbnzGVDRF36K6hjxDP2AWKoNyGWU3ymHkBzSh1DmZxAyE5DpC9T5d` (539540676) | 275,000 |
| Fibonacci | `(12, 13, 21)` | 328 | `ce99a2cdec7c8feac8c8a1df44a9995599ba28653ba47656076533d99328cc4b` | `4YMcD78TF3M1HXHLvxnqpytRtRLBDEns2KLNAetWg4Yo` | 0 | 71,648 | 703,448 | 773,364 | 372 | `5d2WtF5KA8CmH3UyzfND7Zcq4yZxn2E5x2RvQGBogdSihEFvvDU7oJoYHjhSGtWVfmBmoh5zMBREm2xRPFcX7gwT` (539540776) | 340,000 |
| Poseidon2 chain | `(10, 13, 21)` | 2,275 | `2644f1aaace1e4a7de93c573391d32f2b3af59e2976cd60a6942438d029bd423` | `Fjx5qG45oGRspQAw2uTkyBALxMJiUM8fVcWh2XrPDe7` | 0 | 72,696 | 850,467 | 1,009,016 | 552 | `2895BGn5Bc1EfzY91XwrHrrwxcjLkqtd9wd1e3Y7VY7MLMUQkLLyCzBFywwhcET6bCS25HxbxQGo7q9pR5gtJMJh` (539540868) | 345,000 |

Original v1 registration signatures for the three accounts above: `5PfcQtJs9D9EiZeB72vWrVdZcVjktoPXPnYtduxmSweA7sh6nToMNJrfn2XG9czaSQzU8Rh5aDUs3Rw6tMWC4dUG` (Fibonacci 10, 99,612 CU), `aUfGSgVzsb33hND274MCCG27rDyxf35ApQEa4XotARG5WSqZVtkVpJCpiC8dFzHi7HrWyhTJ2gLV7JBpnhbRppZ` (Fibonacci 12, 101,241 CU), `gEsFM7YKs9nKaYupkL5HsPKFV6xv3kkndE54JBZubZPgMtLoA3xAmmQM2E4NsskwXJx4P43PNQbdPdmcvP2imT3` (Poseidon2 chain, 333,440 CU).

### On-chain refusal of registration rules S8–S11

Four invalid AIR descriptions violating rules S8, S9, S10, and S11 were staged and submitted directly to `REGISTER_AIR` (preflight skipped so the verifier executed on chain). Each failed with the exact expected `ERR_REGISTER_BASE + e` custom code, created no AIR account, and had its staging account closed and refunded:

| Rule | Error | Custom code | `REGISTER_AIR` refusal signature (slot) | AIR created | Staging close signature (refund) |
|---|---|---|---|---|---|
| S8 | `ScopeLanes` | `0x11f` | `4b5h4FoUijJQedg719ged5UK5DH3UfsSNEc4aTBjk1fxKZ3LW6KC95hRTDU5qFwYELqrXQRxwqeiYRmV9kwFsw6P` (539540908) | No | `3Zg1id7m9rp4YrCaBGPFZ9Tr8eY79Xdr6voQr7eDdemQMJXZGUeVJ3wESjtgauZiDgnaNfNuY5oaDCavp2TsCNUe` (1,619,675) |
| S9 | `ScopeSums` | `0x120` | `5yFiMmPxzonMUG3ZPfdWfHNDaAUBoUe8FUyE1dKUieC1iCr8pUU8TZAxLKwaDBiMD6E8oxcBjQExmphcnckZ2WCk` (539540941) | No | `FMBJN1AfytXz2iJGU3pQcnLQaZcRutdWHgQm8P1BLWyFQi4gzXXhThQZAb2SoEnRLX7vYvGx9iXxzRjNaqa5TDv` (1,591,350) |
| S10 | `ScopeSelectors` | `0x121` | `2s9DztfioeNFm61WsDqC3TcwdviRRnW4DyBT4X199haiX6EpCndmeVdUJXaT7jpYPTvqtPd9CfxP3UPiZYnznWsa` (539540970) | No | `5zJWuVuV7XvpqHtoFfVApEDWWvJSKqadeGHA7phoQecuWek26eiSVfZgKjuEJ85E719yLRmxsg2GL1UWMoj6115D` (1,599,075) |
| S11 | `DegreeSaturated` | `0x122` | `1FCLJcQCdQAqih3MAP4gjCMRt64X29c3Vdgr9BoB524wmTgP159TGyfzwC7Q7nsFAUtix6SH2z85aegGyGXVoZs` (539540999) | No | `Pqf2DZQBaAJzuYn1N2g3RZSJfhxznxz8FHWUZWxyjaDj63umo6tyGKUe6pJRu2Nw6tgVcz56qaC9jsfa97vSaE1` (1,717,525) |

### Newly registered v2 circuits

Three new circuits were registered (and confirmed idempotent with 0 txs on a second `register_air` call) and verified end to end through `aspis-stark-example-caller` on devnet:

| Circuit | `(n, b, q)` | Desc (B) | AIR ID (SHA-256) | AIR account | Register CU (devnet) | Register txs | `REGISTER_AIR` signature (slot) |
|---|---|---:|---|---|---:|---:|---|
| Payment V2 | `(10, 13, 21)` | 8,967 | `b87c089acef7d705451c9f1ce277fcbf8742c351832ccaddc7b7d9d436fe2e08` | `86MUzh3XTeGh9jV2sdKkeC7Z3bHYLDv6T4zCwraYwFzw` | 802,698 | 13 | `mVk2VKhfHaXAYKoLtMBSfbqSoKi8vdJ1bQffA4g1wnBSAxbz3UVkcQZ5xXoFxwhQGjCjZ1yrpFutTx5ee8APJsw` (539541040) |
| Masked Fibonacci | `(10, 13, 21)` | 327 | `d755afa7c345917da800a5ad78ec7996e39cd89a7873a695f63c485a801c0113` | `A2BU5xeMgEDLe3urieA5HPh1o4Qoq3pLapzJu51f9P6k` | 98,651 | 4 | `4JwzARfFneWnPQZ1KXKEuiBuCkcpiQeaT47hMipb6VTBBJrHdL3Hvcqc4xiSuTyQySZoaQN3E7T7NgxmqwbMSnX2` (539541431) |
| Masked allowlist (`depth=20`) | `(10, 13, 21)` | 3,277 | `b0c3023c7ec293cafb38274a2431e3233429788d5ca4479c95f1c5d1f1907922` | `32tqCTnTR7jprJhUf3Hz33RRUHfZDFnGGiPH4zBTTDBu` | 317,089 | 7 | `2SZE6fupdq2y3zbpLLjTuzfsxeXZCBjMGn4sfvM9iykdPjPn1wD7aujFKLv8Ezd1gYAAMaiBXFVuCLWHyH5ywmZe` (539541548) |

Verification CU, proof sizes, and transactions for the newly registered v2 circuits (LiteSVM figures measured on the exact same production ELFs, LiteSVM 0.16.0 / Agave 4.2.1):

| Circuit | Proof (B) | Upload txs (chunks) | Devnet verify CU | LiteSVM verify CU | CU limit | Verify tx (B) | Verify signature (slot) | Close signature (slot) | Proof rent refunded | Net lamports spent |
|---|---:|---:|---:|---:|---:|---:|---|---|---:|---:|
| Payment V2 `(10, 13)` | 65,372 | 70 (69) | 1,053,948 | 1,054,857 | 1,193,937 | 393 | `Af82Y9zKWELbA4dTdhMuzErES6XYqRYpv8jXgc54AEEC8D7TTFn7EprdEJNzTYJhJ5b8Ek1cgWJThGQkCwARmec` (539541131) | `3mAPvMPw79B9YnaYVyA4guorcq5Pp6eChtiT4B19bGhs81aB9odNiKbvWko8PWu9x3MnxV9DXrNUjf6at1fH8JB9` (539541144) | 168,662,500 | 24,029,425 |
| Masked Fibonacci `(10, 13)` | 60,576 | 54 (64) | 606,478 | 605,674 | 724,837 | 372 | `5Vym6ZzVXfUysMUKKhDAqpfaShUWYbq3Nqxn65Xn2N4LYgFErgZL3cT9Cd75fSLggypnpQ8f6NumH2pZdH861thQ` (539541497) | `5ZdXFm12536bPTLukkrkjfcqNUrFLK1MU39ginUvbmLZSeMr9ENCmCQdccaxoG6QBPPCbsFPYZBudR4N1ujPfQvv` (539541505) | 156,312,800 | 1,636,425 |
| Masked allowlist (`depth=20`) | 61,284 | 65 (64) | 939,759 | 940,326 | 1,097,201 | 400 | `4xAm2mU3HzM36konMLQc2Xe68Tz4sBNCP5diUwvJrNW3v1PtjoBGCA7LVLrqAuus9HaDMDyH56KrwfwMQqprE2uj` (539541623) | `F8vwHNKorY33P4qc9m8vJBnbVFQqe2RuRtehsMFKvEKVo6XMGrfcdMttHc6Qb8g53MCzJ52dNBTEmidAb6kNLht` (539541632) | 158,135,900 | 9,302,675 |

Note: Payment V2 public inputs (1,216 bytes) exceeded the inline verify transaction budget, so `aspis-stark-client` staged them automatically in a temporary `aspis-upload` account and closed it after verification (`5fxp5bquucvhYawGcbG7QCN3HpAXMqXg1cBn92cgp9NfCW44daQkggUnfndGYM2BHDu7yAmqaqvcybyEuPQpjYZJ`, slot 539541136, 3,460,800 lamports refunded). All proof, description, and public-input staging accounts across every devnet test were closed and refunded in full.
