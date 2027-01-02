# Three-Crate Charon / Aeneas Translation Record

Extraction script: `proofs/v2/starkgen/translate/emit_all_crates.sh`
Source commit: `57e5c80ef55` (updated `stark` and `air` for `fits128`; `air_builder` and `prover` unchanged from `63d3e5e079b`)

## Pinned Toolchain

Verified against `proofs/v2/starkgen/translate/tools.sha256`:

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

Reproduction: `ASPIS_TOOLS_BIN=<pinned bin directory> bash proofs/v2/starkgen/translate/emit_all_crates.sh <clone> <work_dir>` (and `emit_slices.sh <clone> <work_dir> air_header` for the committed header slice). By default the scripts copy the tracked sources to `/tmp/aspis-stark-build` with `stage.sh` in the layout these digests were produced in. Two such runs from a clone of this repository produced the digests below byte for byte, and the header slice equals the committed `SolmathStarkAirHeader` files.

The `air` and `prover` outputs record the absolute source path of items from another workspace member (`solmath-stark`, and for `prover` also `solmath-stark-air`), because the members lie outside the directory of the workspace manifest; `stark`, `air_builder` and the header slice reference only their own crate. Their digests therefore depend on the build directory. A run with a different `BUILD_DIR` gave different `air` and `prover` digests and identical files after replacing the build directory prefix; the other digests were unchanged. The earlier `air` and `prover` digests of this table were produced in the source repository checkout, whose path is not recorded, and no clone reproduces them; they are replaced by the `/tmp/aspis-stark-build` digests. The Lean definitions and the statistics in the table above are unchanged.

### `SolmathStark` (`stark`)

| File | SHA-256 |
|---|---|
| `SolmathStark/Funs.lean` | `830a36d06ff76b81447be498e697ae3986b3cbf49435e15038eb5e8834f03cba` |
| `SolmathStark/Types.lean` | `6783d2b1b00f1adfc22d0c78f4f83ca0c301d114fce7b4aae2132e9fbd7eb481` |
| `SolmathStark/FunsExternal_Template.lean` | `bdafb5a70d092d592ad1d076c60c58ea3a0f00624bbf381958c42651f508b28c` |
| `SolmathStark/TypesExternal_Template.lean` | `5c74ec20c29fdc9ac1850ff212aa32cea36f6b8bab25afe99f8df08ef1201e33` |

### `SolmathStarkAir` (`air`)

| File | SHA-256 |
|---|---|
| `SolmathStarkAir/Funs.lean` | `0eedb9886bf888b8452783e6354b9297cabf2427c2b320fc278d262ed595ddb4` |
| `SolmathStarkAir/Types.lean` | `e5669190d3cc93456d619cc298639448127cce83955f19898af2b48648b211ee` |
| `SolmathStarkAir/FunsExternal_Template.lean` | `6629be03a29ffbbf63ed16993a86058025a3015152e4966a9381274a193c0b7e` |
| `SolmathStarkAir/TypesExternal_Template.lean` | `78fc120090d81b3979ce6385747c74dcd8717b9c251a666fbddaf5fd2a27d8e7` |

### `SolmathStarkAirBuilder` (`air_builder`)

| File | SHA-256 |
|---|---|
| `SolmathStarkAirBuilder/Funs.lean` | `c3c30925b612a4461a22833a60133faa8c3f589c55ba5572cd53a3175cd2a5fe` |
| `SolmathStarkAirBuilder/Types.lean` | `1ae2ab186cb2cb2942839c94ea4af2e9a24d4ee0b067f61602a78a91bb223b5d` |
| `SolmathStarkAirBuilder/FunsExternal_Template.lean` | `b85e0d78beabde4d17e7084ceda9510561bd643d10a8815cf9226a19bba5b719` |

### `SolmathStarkProver` (`prover`)

| File | SHA-256 |
|---|---|
| `SolmathStarkProver/Funs.lean` | `950141abd210142ac7b14edb855214b0a9a849cb2af1db24a69164e34f9f216d` |
| `SolmathStarkProver/Types.lean` | `4ee59dca53f21a7463f033f98fd24e845cf3f56cfa311eef764d737cda8b33e5` |
| `SolmathStarkProver/FunsExternal_Template.lean` | `de22a29362732a34fdb4e9d7fed1f8721f12226310b317d08b0641c7efb54a07` |
| `SolmathStarkProver/TypesExternal_Template.lean` | `ea0a597346498ea3637e946e45de0366f5591f0668ba4792159cb4564d4ce7f1` |

## Committed Slice Verification Against Pinned Source (2027-01-02)

Both legacy slice overlays failed their source SHA-256 checks against the pinned tree (`crates/solmath-stark-air/src/air.rs` is `1eec298d37864fb31013fd0113ab67bcdefbb117dc73ffb9f019014d99362f1b`, which already defines `HeaderView` and `view_header` natively; `crates/solmath-stark/src/ok128.rs` is `666ad16bb666e2625d74849e63a09bb9c6ffaeb20a72329bddc4b61477db1e69`, which already uses checked arithmetic, `ok128_ok`, and `fits128`). Both slices were regenerated directly from the pinned source with zero overlays using the pinned `charon`/`aeneas` release flags (`CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false`, one translator process at a time, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout --kill-after=10 600`, `pgrep -u $USER -x aeneas` empty before and after):

- **`SolmathStarkAirHeader` (replaced from pinned source; obsolete `overlay_air_header.py` removed):**
  - Extraction: Charon exit `0` (`3.41 s`, `224,796 KiB`, `0` swaps); Aeneas exit `0` (`3.90 s`, `302,016 KiB`, `0` swaps); zero external axioms.
  - Diff vs prior committed files: `Types.lean` adds `| ScopeDomains : air.Error` and updated source-line comments; `Funs.lean` updates source-line comments only (Lean definitions identical).
  - Updated committed digests:
    - `SolmathStarkAirHeader/Types.lean`: `ddf3d845ef6792cf690bbc154b509d145f6971ad627376558f7a9d48b6e92da3` (was `b4ddb873185cf6da59a5d283e44ee699e8c1eec8dcef5d486264b953b004f9c3`)
    - `SolmathStarkAirHeader/Funs.lean`: `5c72d9734aee9d109b5d21c159eb8950ad4dbc14a747e5c4550491c702921e48` (was `473738a999ed8b9299553b22e373d1a79b48906ba7e03b9b294b5ccda055d23a`)
  - Focused compile verification on Lean `4.36.0-rc2` (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `timeout 900`, `-j1`): `SolmathStarkAirHeader/Types.lean` exit `0` (`1.05 s`, `1,473,328 KiB`, `0` swaps), `SolmathStarkAirHeader/Funs.lean` exit `0` (`1.49 s`, `1,498,560 KiB`, `0` swaps), and unchanged `StarkGen/Translate/HeaderRefinement.lean` (`106a9c987c81f712c9fb7e030daf04508a5b6796b9adbb13e112854bc237c8f5`) exit `0` (`18.28 s`, `3,812,600 KiB`, `0` swaps). All four theorems (`valid_v2_flags_spec`, `formatOk_flags_agree`, `view_header_refines_directory`, `view_header_of_decodes_registered`) depend only on `[propext, Classical.choice, Quot.sound]`.
- **`SolmathStarkOk128` (removed together with `overlay_ok128.py`):**
  - Extraction: Charon exit `0` (`2.31 s`, `226,228 KiB`, `0` swaps); Aeneas exit `0` (`10.42 s`, `1,139,832 KiB`, `0` swaps).
  - Regenerated digests (`Types.lean` `a8c8164528213da540d176eaba1fdd46b384912cd0e6b967643435d26eb64407`, `Funs.lean` `10b98ae9a88807cf44b28a7944dc1c732e538733179026592b32d06417a6aeaa`, plus `FunsExternal_Template.lean` `3034cb9beaa61966f843881899641b2d10431f73ca21fd74247c93778680b0ed`) differed from the stale committed files (`Types.lean` `af85a0cf8e6a080407753653346a796c8f33ed7a08eda5e3eab5421017e8f981`, `Funs.lean` `e1db8219303a5a12ab8d811b698238efee2ab47674c2cb8573132c5cf6002093`), and no module in this tree imports `SolmathStarkOk128` after removing `Ok128Refinement.lean`. Both files and `overlay_ok128.py` (`aeca54f5b51261862261bd635a40b240485cba92e9f9a57d220be98b3ca891ce`) were removed; full `ok128` translation (including `fits128`) is produced by `emit_all_crates.sh` target `stark`.
