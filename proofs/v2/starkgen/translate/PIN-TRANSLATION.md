# Three-Crate Charon / Aeneas Translation Record

Extraction script: `proofs/v2/starkgen/translate/emit_all_crates.sh`
Source commit: `57e5c80ef55` (`aspis-stark-pin2`, updated `stark` and `air` for `fits128`; `air_builder` and `prover` unchanged from `63d3e5e079b`)

## Pinned Toolchain

Verified against `proofs/v2/extract/tools.sha256`:

- `charon 0.1.315` (`57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851`)
- `charon-driver` (`6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845`)
- `aeneas 0d21a9ec` (`230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91`)
- `RUSTUP_TOOLCHAIN=nightly-2026-09-17`
- Charon flags: `--preset aeneas --mir built --sysroot default --include core::option::Option --include core::result::Result`
- Aeneas flags: `-diagnose-translation -sequential -no-progress-bar -abort-on-error -max-recdepth 4096 -backend lean -split-files`
- Cgroup cap per invocation: `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout --kill-after=10 600`

## Per-Crate Translation Table

| Target | Crate / features | Charon (exit / wall / peak RSS / swap) | Aeneas (exit / wall / peak RSS / swap) | Defs translated (total / non-loop / loops) | Failing | Local opaque | Timeouts | `sorry` | External axioms (`FunsExternal_Template.lean`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `stark` | `crates/solmath-stark` | `0` / 1.27 s / 308,540 KiB / 0 | `0` / 113.11 s / 1,469,276 KiB / 0 | **405** (193 / 212) | **0** | **0** | **0** | **0** | 56 |
| `air` | `crates/solmath-stark-air` (default) | `0` / 1.82 s / 303,656 KiB / 0 | `0` / 116.17 s / 1,997,600 KiB / 0 | **797** (438 / 359) | **0** | **0** | **0** | **0** | 54 |
| `air_builder` | `crates/solmath-stark-air --features builder` (`builder::decode`) | `0` / 1.74 s / 306,500 KiB / 0 | `0` / 22.01 s / 1,043,628 KiB / 0 | **159** (77 / 82) | **0** | **0** | **0** | **0** | 1 |
| `prover` | `crates/solmath-stark-prover --features serial` | `0` / 1.01 s / 257,156 KiB / 0 | `0` / 63.80 s / 1,904,496 KiB / 0 | **819** (341 / 478) | **0** | **0** | **0** | **0** | 84 |

## Documented Exclusions (Outside Target Entry Points)

- `crates/solmath-stark`: outer `&[&[u8]]` compatibility wrappers (`verify`, `verify_recording`, `semantic::seed` — superseded on-chain by translated `verify_flat` / `semantic::seed_flat`), off-chain diagnostic helpers (`verify_explained`, `merkle::walk_tree`), derived `core::fmt::Debug` impls.
- `crates/solmath-stark-air`: derived `Debug` impl `solmath_stark_air::validate::{core::fmt::Debug<solmath_stark_air::validate::Located>}` and outer `&[&[u8]]` piece-concatenation adapter `solmath_stark_air::interface::evaluate_pieces` (superseded on-chain by translated `interface::evaluate_flat`).
- `crates/solmath-stark-prover`: CLI/demo module `demo.rs`, CLI encoder `trace::TraceFile::encode` (`trace::TraceFile::decode` is translated), outer `dyn` / `&[&[u8]]` / `Instant` / `f64` compatibility wrappers (`air::{concat, prove_air, prove_air_config, try_prove_air_fresh, prove_air_fresh}`, `prove::{prove, prove_timed, prove_timed_beyond_limits}`, `opening::materialize_weights`, `sumcheck::prove_rounds` — superseded by translated `*_seeded` / `*_typed` entry points), and the multi-threaded `std::thread::scope` implementation of `portable::par_ranges` (under `--features serial`, `portable::par_ranges` delegates to the translated sequential twin `portable::par_ranges_seq`, tested equal by `portable::tests::par_ranges_matches_par_ranges_seq` and byte-identical across all 7 fixed-seed proofs in `proof_bytes_pin`).

## Generated Lean SHA-256 Digests (Not Committed)

### `SolmathStark` (`stark`)

| File | SHA-256 |
|---|---|
| `SolmathStark/Funs.lean` | `26111b90f3d4ddd0073c50fa251e6fb245c695c0e40f2cbba879e3c38ac09f1b` |
| `SolmathStark/Types.lean` | `6e967eb2f58dde86206453ed71972565a5e8ca470b71f23b2eda7878f6e95cf3` |
| `SolmathStark/FunsExternal_Template.lean` | `cdbcc56c3aa2abda7818836977698907b7f1b91f6d33ed1f36661d791f04fe17` |
| `SolmathStark/TypesExternal_Template.lean` | `caaa32b21ff31f5a2981c1b29861cd3ed85b8116642a51f3e8eaabcc3551f824` |

### `SolmathStarkAir` (`air`)

| File | SHA-256 |
|---|---|
| `SolmathStarkAir/Funs.lean` | `c0cfe796466432cfaf971582ce52440a274bdf4f76457e3386ea85b1e30c91c4` |
| `SolmathStarkAir/Types.lean` | `c5be27044237c7a5ac3f28cd251aa6baf95cf4c528076c4c6fc4e00841e0317a` |
| `SolmathStarkAir/FunsExternal_Template.lean` | `d65befc8bd1e855eb79a6ecb4b867180693d9815a70dd8a5f09b8115db30e8cc` |
| `SolmathStarkAir/TypesExternal_Template.lean` | `eb0e574e15e5a22aeca7044fe9e12f535ff67139afe891e92be73dfbee21cdb2` |

### `SolmathStarkAirBuilder` (`air_builder`)

| File | SHA-256 |
|---|---|
| `SolmathStarkAirBuilder/Funs.lean` | `d52d9e4bc42661853a425f3d3ccd9066c98d14f54f91edf7b2e2c1dbc3dd1b68` |
| `SolmathStarkAirBuilder/Types.lean` | `ac31844fea4cb262c1d7db10f0b7217ff6ef86adfe7bc641ee21352d116a9d21` |
| `SolmathStarkAirBuilder/FunsExternal_Template.lean` | `30fc488cb21159f396a5935dcefa5a5407ff8b98db32d85dbf36bd5c8b370e8d` |

### `SolmathStarkProver` (`prover`)

| File | SHA-256 |
|---|---|
| `SolmathStarkProver/Funs.lean` | `d39df25c1826d722244ba6ea35847e90985ecc7cedb298cd3add1d7a22ff86e7` |
| `SolmathStarkProver/Types.lean` | `b66d49eee370a3f0fb41969c446b69387870b971f873047a1ed4e1fee675b302` |
| `SolmathStarkProver/FunsExternal_Template.lean` | `030e54e1de2f9257498aae4c5cf806a0d2088ab297517bad4ed15925937fb7c6` |
| `SolmathStarkProver/TypesExternal_Template.lean` | `5f53a0ecc30f5aff81fadec8d6c78d0594132175c8e8a20b8e1de02ee3c2e962` |

## Committed Slice Verification Against Pinned Source (2027-01-02)

Both legacy slice overlays failed their source SHA-256 checks against the pinned tree (`crates/solmath-stark-air/src/air.rs` is `1eec298d37864fb31013fd0113ab67bcdefbb117dc73ffb9f019014d99362f1b`, which already defines `HeaderView` and `view_header` natively; `crates/solmath-stark/src/ok128.rs` is `666ad16bb666e2625d74849e63a09bb9c6ffaeb20a72329bddc4b61477db1e69`, which already uses checked arithmetic, `ok128_ok`, and `fits128`). Both slices were regenerated directly from the pinned source with zero overlays using the pinned `charon`/`aeneas` release flags (`CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false`, one translator process at a time, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout --kill-after=10 600`, `pgrep -u $USER -x aeneas` empty before and after):

- **`SolmathStarkAirHeader` (replaced from pinned source; obsolete `overlay_air_header.py` removed):**
  - Extraction: Charon exit `0` (`3.41 s`, `224,796 KiB`, `0` swaps); Aeneas exit `0` (`3.90 s`, `302,016 KiB`, `0` swaps); zero external axioms.
  - Diff vs prior committed files: `Types.lean` adds `| ScopeDomains : air.Error` and updated source-line comments; `Funs.lean` updates source-line comments only (Lean definitions identical).
  - Updated committed digests:
    - `SolmathStarkAirHeader/Types.lean`: `a214162ea5f8a8640d8c0b034594ac70f9c1ea83a4f32f504762f9f916f2ca02` (was `b4ddb873185cf6da59a5d283e44ee699e8c1eec8dcef5d486264b953b004f9c3`)
    - `SolmathStarkAirHeader/Funs.lean`: `41638054a694a9f88b6e643eb2ee9f0b2d91a9d30d7104a8b87dc45683a5de6b` (was `473738a999ed8b9299553b22e373d1a79b48906ba7e03b9b294b5ccda055d23a`)
  - Focused compile verification on Lean `4.36.0-rc2` (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout 900`, `-j1`): `SolmathStarkAirHeader/Types.lean` exit `0` (`0.93 s`, `1,473,012 KiB`, `0` swaps), `SolmathStarkAirHeader/Funs.lean` exit `0` (`1.39 s`, `1,496,524 KiB`, `0` swaps), and unchanged `StarkGen/Translate/HeaderRefinement.lean` (`bede9a4197861ada49e264511bfe2531fd214742f18edb596e27eebad5ce9881`) exit `0` (`17.25 s`, `3,799,496 KiB`, `0` swaps). All four theorems (`valid_v2_flags_spec`, `formatOk_flags_agree`, `view_header_refines_directory`, `view_header_of_decodes_registered`) depend only on `[propext, Classical.choice, Quot.sound]`.
- **`SolmathStarkOk128` (removed together with `overlay_ok128.py`):**
  - Extraction: Charon exit `0` (`2.31 s`, `226,228 KiB`, `0` swaps); Aeneas exit `0` (`10.42 s`, `1,139,832 KiB`, `0` swaps).
  - Regenerated digests (`Types.lean` `a8c8164528213da540d176eaba1fdd46b384912cd0e6b967643435d26eb64407`, `Funs.lean` `10b98ae9a88807cf44b28a7944dc1c732e538733179026592b32d06417a6aeaa`, plus `FunsExternal_Template.lean` `3034cb9beaa61966f843881899641b2d10431f73ca21fd74247c93778680b0ed`) differed from the stale committed files (`Types.lean` `af85a0cf8e6a080407753653346a796c8f33ed7a08eda5e3eab5421017e8f981`, `Funs.lean` `e1db8219303a5a12ab8d811b698238efee2ab47674c2cb8573132c5cf6002093`), and no module in this tree imports `SolmathStarkOk128` after removing `Ok128Refinement.lean`. Both files and `overlay_ok128.py` (`aeca54f5b51261862261bd635a40b240485cba92e9f9a57d220be98b3ca891ce`) were removed; full `ok128` translation (including `fits128`) is produced by `emit_all_crates.sh` target `stark`.
