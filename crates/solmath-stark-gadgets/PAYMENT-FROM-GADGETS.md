# Rebuilding the Aspis V2 payment statement from gadgets

This document evaluates whether `solmath-stark-gadgets` and `solmath-stark-circuit` are sufficient to express the Aspis V2 payment statement (`crates/aspis-statement/src/pool_v1/f5w24_terminal.rs`, `f5w24_trace.rs`, `f5w24_copy.rs`, and the bytecode reference `payment_air()` in `aspis-stark-air-payment-tests/tests/payment/mod.rs`). The rebuilt circuit lives in the standalone test crate `aspis-stark-gadgets-payment-tests` (both test crates are in the source repository and not included here), accepts witnesses derived from real transfer and withdrawal fixtures with the exact 304 public inputs of `payment_air()`, rejects mutated witnesses for every component, compiles to a registered AIR description with a static verify ceiling of `1,363,701 CU` (below the `1,390,000 CU` registration limit), and proves and verifies end to end.

## 1. Payment components and gadget mapping

The Aspis V2 payment statement proves in one circuit either a private transfer (`var = 1`, spending one note and creating recipient and change notes) or a withdrawal (`var = 0`, spending one note, releasing a public amount, and creating a change note) while appending the output pair leaf to a depth-20 live incremental Merkle tree. Every Poseidon2-24 hash in the statement uses the Plonky3 width-24 M31 constants, which match `solmath-fields 0.1.0` bit for bit.

| Payment component | Exact relation in V2 (`f5w24_terminal.rs` / `f5w24_trace.rs`) | Gadget coverage in `aspis-stark-gadgets-payment-tests` | Blocks (rows) |
|---|---|---|---|
| Public inputs and statement validation | 304 M31 values (`var`, `bits[20]`, `onehot[20]`, `fee`, `asset`, `amount`, `anchor[10]`, `nullifier[10]`, `recipient[10]`, `change[10]`, `next_root[10]`, `nf_carry[10]`, `frontier[20][10]`); `payment.validate()` and `validate_transition_24` run in the public-input encoder | Same 304 public inputs in exact `payment::encode_publics` order; `var`, `bits[0..20]`, and `onehot[0..20]` declared with `Circuit::public_bit` (`pub_type = 1`, checked `< 2` by the verifier core and lowered to `SEL`) | — |
| Split-key derivation | `ak = hash(AUTH_DOMAIN, sk[10])`; `owner = compress(OWNER_TWEAK, nk[10], ak[10])` | `hash` + `compress` (`ak` carried from block 0 to block 1 with 0 copy links; `nk[0..10]` stored at row 16) | 2 blocks (0–1) |
| Input note commitment | `in_cm = hash(DOMAIN_NOTE, [owner(10), salt(10), in_val, asset])` (22 elements) | 2-block Poseidon2 sponge with chunk-2 `aux[0..3]` absorption (`salt[4..7]` on row 11, `salt[7..10]` on row 12, `in_val` on row 13, `asset` on row 14) | 2 blocks (2–3) |
| Input pair-leaf compression and occupancy | `selected_second`, `second_occupied` boolean; `selected_second -> second_occupied = 1`; `(left, right) = selected_second ? (other, in_cm) : (in_cm, other)`; `permute(left \|\| right \|\| 0 \|\| 0 \|\| second_occupied \|\| PAIR_LEAF_COMPRESSION_TWEAK)[0..10]` | `boolean`, `conditional_equal`, `Poseidon2Unit::define_input` selection on prelude row 63, and one `POS2` block | 1 block (4) |
| Input Merkle membership and 8-lane super-root | 20-level lane tree + 3-level super-root tree, both using `compress(MERKLE_NODE_COMPRESSION_V3_TWEAK, l, r)`; root equals `pub_anchor` | Single depth-23 `merkle_path` (concatenating the 20 lane bits and 3 super-root bits, and the 20 + 3 siblings) | 23 blocks (5–27) |
| Nullifier derivation | `nf_state = hash_state(DOMAIN_NULLIFIER, [nk(10), salt(10)])` (20 elements); `nf_state[0..10] == pub_nullifier` | 2-block Poseidon2 sponge receiving `nk[0..10]` and `salt[0..10]` via 4 `copy_tuple` links | 2 blocks (28–29) |
| Faerie Gold output-salt squeezes | `T_chg = permute(nf_state + [DOMAIN_CHANGE_SALT, 0^23])`, `T_rec = permute(nf_state + [DOMAIN_RECIPIENT_SALT, 0^23])`; salts are `T[10..14] \|\| T[0..6]` | `Poseidon2Unit` carry for `T_chg` (0 links); one 24-lane `copy_tuple` of `nf_state` from block 29 to block 33 prelude for `T_rec` | 2 blocks (30, 33) |
| Output note commitments | `chg_cm = hash(DOMAIN_NOTE, [chg_owner, chg_salt, chg_val, asset]) == pub_change`; `rec_cm = hash(DOMAIN_NOTE, [rec_owner, rec_salt, out1_val, asset])`, bound to `pub_recipient` when `var = 1` | 2-block Poseidon2 sponges; `T[10..14]` carried, `T[0..3]` and `T[3..6]` linked via 2 `copy_tuple`s per commitment | 4 blocks (31–32, 34–35) |
| Output pair-leaf compression | `var = 1`: `(rec_cm, chg_cm, occ = 1)`; `var = 0`: `(chg_cm, 0, occ = 0)`; tweak `PAIR_LEAF_COMPRESSION_TWEAK` | `Poseidon2Unit` carry of `rec_cm`, one 10-lane `copy_tuple` of `chg_cm` from block 32 to block 36 prelude, prelude `SEL` mux by `pub_var`, and one `POS2` block | 1 block (36) |
| Live-lane incremental Merkle append | 20 levels from `output_pair`: at level `l`, `bit = pub_bits[l]`, `left = bit ? pub_frontier[l] : cur`, `right = bit ? cur : PAIR_EMPTY_ROOTS_24[l]`; at the unique carry level (`pub_onehot[l] = 1`), `cur == pub_nf_carry`; final output equals `pub_next_root` | 20 `POS2` blocks; two `bind_blocks` (`DOTS`) instructions for all 20 frontier and 20 empty-root bindings, two 10-equation pass-through selector groups, and one `bind_blocks` (`DOTS`) for all six 10-element public digests | 20 blocks (37–56) |
| Value range checks and fee conservation | `in_val`, `out1_val`, `partial = in_val - out1_val`, `chg_val` each in `[0, 2^30)`; `partial - chg_val = fee`; `(1 - var) * (out1_val - amount) = 0` | One vertical 30-bit `range_check` on `val` across rows `960..964` (8 digit columns), running-balance column `bal`, 6 row constraints, and `conditional_equal` for withdrawal amount | 4 rows (`960..963`) |
| Cross-block wiring (copy links) | 139 tuple copy links across 12 patterns in `COPY_LINKS_24` (some gated by `var` or `bits[l]`) | 10 tuple links + 6 scalar links (16 total, `n_p = 1, n_c = 2`, 9 windows, 32 table entries) | 16 links |

Every component of the payment statement is covered. Nothing in the statement was omitted or weakened.

## 2. Optimization progression (`solmath-stark-circuit`)

Starting from the round-1 baseline, four ranked compiler and API additions were implemented in `solmath-stark-circuit` (with the 240-random-circuit differential gate and registration rules S8 to S11 passing after each step):

| Stage | Interp ceiling (CU, static) | Verify ceiling (CU, static) | Delta verify (CU) | Program instrs | Constraint lanes | Description bytes | Proof bytes | Fits 1 tx (`<= 1,390,000`) |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| Baseline (round 1) | 1,275,180 | 2,116,270 | — | 3,060 | 208 | 26,713 | 66,724 | no |
| + `copy_tuple` / `copy_tuple_when` | 854,310 | 1,680,717 | -435,553 | 3,002 | 198 | 24,543 | 65,324 | no |
| + `bind_blocks` (`DOTS` lowering) | 573,110 | 1,396,130 | -284,587 | 981 | 95 | 10,993 | 65,324 | no |
| + Disjoint-row constraint packing | 553,980 | 1,376,959 | -19,171 | 915 | 29 | 10,829 | 65,324 | yes |
| + `public_bit` (`pub_type = 1`, `SEL`) | 540,800 | 1,363,701 | -13,258 | 846 | 27 | 10,518 | 65,324 | yes |
| + `SELPROD`+`MUL` fallback (no-copy circuits) | 540,800 | 1,363,701 | 0 | 846 | 27 | 10,518 | 65,324 | yes |

Total reduction on `gadget_payment`: `-752,569 CU` verify ceiling (`-734,380 CU` interpreter ceiling), `-2,214` instructions, `-181` constraint lanes, `-16,195` description bytes, and `-1,400` proof bytes.

## 3. Cost comparison against `payment_air()`

Both circuits were compiled and measured in `aspis-stark-gadgets-payment-tests/tests/payment_from_gadgets.rs` (`cargo test --release`). Static ceilings come from `solmath_stark_air::register` and `solmath_stark_circuit::ceiling::verify_ceiling`; estimated verification CU is `verify_ceiling x 0.918` (the highest measured ratio across verifier-program profiles). For context, on sBPF v3 (overflow checks off, `crates/solmath-stark-air/CU.md`), `payment_air()` measures `294,455 CU` for `evaluate` (versus its `586,918 CU` static interpreter ceiling), and the reference V2-PIN-9 + FOLDPIN verifier measures `1,065,065 CU` adversarial peak.

| Metric | `payment_air()` (hand-written AIR) | `gadget_payment` (rebuilt from gadgets) | Difference |
|---|---:|---:|---:|
| Trace rows | 1,024 (`2^10`) | 1,024 (`2^10`) | 0 |
| Poseidon2 blocks | 57 | 57 | 0 |
| Committed columns (`base + C2 + C1`) | 30 (`27 + 2 + 1`) | 40 (`37 + 2 + 1`) | +10 base |
| Sumcheck degree | 27 | 27 | 0 |
| Program instructions | 295 | 846 | +551 |
| Constraint lanes (`EMIT`) | 33 | 27 | -6 |
| Registers | 452 | 354 | -98 |
| Copy links (entries, sides, windows) | 139 tuple (278, `2+2`, 20) | 16 (10 tuple + 6 scalar; 32, `1+2`, 9) | -123 links, -1 side, -11 windows |
| Protocol config (`log_blowup`, `queries`, `ood`, openings) | `13, 21, 3`, 3 openings (`2^-133`) | `14, 19, 2`, 2 openings (`2^-130`) | higher blowup, fewer queries/openings |
| Interpreter static CU ceiling | 586,918 CU | 540,800 CU | -46,118 CU |
| Core verification model (`verify_ceil - interp_ceil`) | 824,073 CU | 822,901 CU | -1,172 CU |
| Verifier static CU ceiling | 1,410,991 CU | 1,363,701 CU | -47,290 CU |
| Estimated verification CU (`ceiling x 0.918`) | 1,295,290 CU | 1,251,878 CU | -43,412 CU |
| Proof size | 65,372 bytes | 65,324 bytes | -48 bytes |
| Description size | 9,260 bytes | 10,518 bytes | +1,258 bytes |
| Proving time (measured, release mode) | ~5 s (`config1` prover) | 5.74 s (transfer), 5.67 s (withdrawal) | comparable |

### Exact interpreter ceiling breakdown

| Category | `payment_air()` CU | `gadget_payment` CU | Difference |
|---|---:|---:|---:|
| Setup + publics | 9,080 | 9,080 | 0 |
| `POS2` | 125,000 | 125,000 | 0 |
| `LOGUP` | 284,480 | 136,750 | -147,730 |
| Arithmetic (`ADD`/`SUB`/`MUL`/`PMA`/`LINC`/`SEL`/...) | 79,560 | 190,960 | +111,400 |
| Loads (`LDCOL`/`LDPUB`/`LDK`/...) | 2,700 | 4,280 | +1,580 |
| Selectors (`SELPROD`/`ROWSEL`) | 16,240 | 16,360 | +120 |
| `DOTS` + `SELSUM` | 57,488 | 47,500 | -9,988 |
| `EMIT` + theta combination | 12,370 | 10,870 | -1,500 |
| **Total interpreter static ceiling** | **586,918** | **540,800** | **-46,118** |

## 4. Remaining layout difference

The one hand-tuned mechanism in `payment_air()` not used by `gadget_payment` is the third opening `xor(12)`, which lets `payment_air()` pack 30-bit binary decompositions inside the 24 Poseidon2 state columns instead of committing 8 range-check digit columns plus `val` and `bal`. Because `gadget_payment` uses only two openings (`IDENTITY`, `SUCCESSOR`) and automatic parameter selection picks `log_blowup = 14, queries = 19, ood_points = 2` (2^-130 security bound), the smaller opening/query core cost offsets the 10 extra base columns (`822,901 CU` vs `824,073 CU` in the core model), and the smaller copy table (`16` links vs `139`) puts `gadget_payment`'s static verify ceiling (`1,363,701 CU`) below both `1,390,000 CU` and `payment_air()` (`1,410,991 CU`).

## 5. Verification result

`aspis-stark-gadgets-payment-tests/tests/payment_from_gadgets.rs` passes all tests:

* Six real V2 payment fixtures (transfers and withdrawals, varying fees, leaf counts, and second-slot occupancy) produce public-input vectors identical to `payment::encode_publics` and pass `Circuit::check`.
* Fifteen mutation cases (corrupted `auth_secret`, `nk`, `salt`, occupancy violation, lane sibling, super-root bit, fee mismatch, inflated change, modular underflow in `partial`, wrong `asset_id`, wrong recipient or change owner, corrupted frontier, wrong carry frontier, withdrawal amount mismatch, and direct trace-cell tampering) are rejected by `Circuit::check`.
* Both a real transfer fixture and a real withdrawal fixture compile, register under `solmath_stark_air::register`, prove (`5.74 s` and `5.67 s`, `65,324` bytes), pass `Compiled::verify`, and reject tampered public inputs.
