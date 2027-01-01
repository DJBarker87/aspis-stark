# Masking in the prover

This file describes what the V2 payment prover randomises, which of those pieces the generic prover can apply to an arbitrary AIR, and what `AirRandomness::Seed` (`src/mask.rs`) does today. It makes no zero-knowledge claim for any AIR; it lists what is drawn at random and what the proof reveals.

## 1. What a proof reveals about the committed columns

For a proof of `2^n` rows with `c` committed columns, the verifier sees, as functions of the column coefficients:

1. the zerocheck sumcheck round polynomials, `n` rounds of `sumcheck_degree + 1` coefficients of `F` (with a mask: of `mask + eta * C`);
2. the claims of every column at every opening point (`num_points` points) and, with a mask column, the mask-point claims;
3. the claims at `ood_points` out-of-domain circle points (two `F` values per point and column, through `x` and `y`);
4. the boundary value: the batched coefficient vector's sum over the rows the circuit's boundary functional selects (zero length without ZK);
5. the two fold round polynomials and the final message (`2^(n-4)` values of `G`) of the batched, folded vector;
6. at each of `queries` query positions, the four fibre values of every column, the folded leaf, and the three leaf salts;
7. the Merkle roots and multiproof nodes of the three trees.

Items 2 to 6 are linear functionals of the coefficient vectors; item 1 is a polynomial function of the trace and the challenges. Items 6 and 7 are hiding only through the salts: an unopened leaf is `H(tag || leaf || salt)` with a 32-byte secret salt.

## 2. What V2 randomises (configuration 1)

The V2 payment prover (`crates/aspis-r1-cost-probe/src/f5w24_prover.rs`, `prove_f5w24_attempt`) derives every secret from one master seed per attempt:

- **Mask column D** (a C1 extension column). 280 coefficient positions (`selected` in `f5w24_rank.rs`) hold the coefficients of ten univariate polynomials of degree 27, `p_i(x_i)`; the sumcheck runs on `sum_i p_i(x_i) + eta * C(x)`, with the initial claim `mask_sum = 512 * sum_i (p_i(0) + p_i(1))` sent in semantic row 16. The remaining 744 positions are uniform in `F`. D is balanced: its sum over the inactive rows is zero (one inactive spare row absorbs it). The verifier side of this layout is `PaymentZk` (the `ZkWeights` of configuration 1), which knows the 280 positions.
- **Inactive-row noise on the base trace** (`apply_hiding_noise_24`). Every relation-free base cell (`is_free_base_cell_24`, an explicit table: local rows 13 to 15 of the 57 Poseidon2 blocks, lane ranges per local row in blocks 57 to 63, the auxiliary columns outside the partial-round rows, and row 1023 of every column) is replaced by a uniform M31 value, and row 1023 of every base column is then set so that the column's inactive-row sum is zero.
- **Copy-helper padding.** The LogUp helpers H1 and H2 get uniform `F` values on inactive rows, balanced to an inactive-row sum of zero, added to the active helper values.
- **Leaf salts.** One salt seed per tree (C1, C2, folded), `salt(u) = H(seed || u32le(u))`.
- **Boundary value.** Because every committed column is balanced on the inactive rows, the revealed boundary value (item 4) is zero for every honest proof.
- **Rank guard** (`hiding_rank_f5`, `trace_guard_w24`). After the queries are drawn, the prover checks that the revealed linear functionals (items 2, 3, 5, 6, restricted to the randomised positions of H1, H2 and D, and per base column to its noised cells) have the ranks the hiding argument needs. If not, the attempt is discarded and the next attempt uses the seed `H("UNPROVED:V2:F5W24:RETRY" || master || [k])`, up to eight attempts. The proof carries no attempt index.

## 3. Generic and payment-specific parts

| Piece | Generic for any AIR? | What it depends on |
|---|---|---|
| Leaf salts from a secret seed | Yes | Nothing circuit-specific. |
| Uniform values in a mask column that the constraints do not read | Yes | The AIR format's mask column (registration rule S1: the last column, a C1 column). |
| Sumcheck mask (`p_i` in the mask column) | Needs a generic verifier-side `ZkWeights` | The core's `ZkWeights` trait exists, but the only implementations are `PaymentZk` (V2 positions for `n = 10`, degree 27) and `NoZk`. A generic layout (for example `n (d + 1)` positions chosen by a rule from `n` and `sumcheck_degree`) would need a `ZkWeights` implementation in the verifier build; the prover side (`ProverZk`) is already generic. |
| Noise on free base cells | Per AIR | Which cells no constraint reads is a property of the program; an AIR would have to declare them (for example a row set of inactive rows and a lane mask), and a per-AIR argument that the declared cells are unconstrained is needed. |
| Helper padding | Per AIR | Requires the helper constraints to vanish on the padded rows and the LogUp sums to ignore them (the payment's `(1 - act) h` helper sum); this depends on how the AIR gates its `LOGUP`. |
| Boundary balancing | Generic once free cells are declared | One free cell per column absorbs the inactive-row sum. |
| Rank guard | Generic algorithm, per-AIR inputs | The check (rank of the revealed functionals restricted to the randomised positions) is linear algebra over the same functionals for every AIR; its inputs are the declared randomised positions. The retry schedule is generic (`prove::prove_retrying`, the guard hook `ProverZk::guard`). |

A hiding argument for an arbitrary AIR would additionally have to cover item 1 (the round polynomials of `C` without a sumcheck mask are functions of the witness) and show that the number of randomised positions per column exceeds the number of revealed functionals on that column. V2's argument does this for one fixed trace layout; it does not transfer to another layout without redoing it.

## 4. What `AirRandomness::Seed` does

`prove_air` with `AirRandomness::Seed(seed)`, the mode the CLI uses:

- draws the three leaf-salt seeds from `seed` (`SaltSeeds::from_seed`: `H("ASPIS-STARK:PROVER:LEAF-SALTS" || seed || tag)`);
- if the description has a mask column, fills it with one uniform element of `F` per row (`mask::mask_column`: `H("ASPIS-STARK:PROVER:MASK-SEED" || seed)` as column seed, then rejection sampling of `H("ASPIS-STARK:PROVER:MASK-COLUMN" || column seed || u32le(row) || [t])` against the V2 bound `U - (U mod p^5)`);
- uses a zero sumcheck mask and a zero boundary functional (`mask::ZeroMask`), matching the core's `NoZk` weights;
- leaves the base, C1 and helper columns exactly as the trace gives them.

So what is randomised per proof: the salts of every leaf, and every value of the mask column. The mask column is read by no constraint and contributes to the batched openings, the OOD claims and the folded vector. The base and helper columns are not randomised, the sumcheck round polynomials are those of `eta * C` with no mask term, and the point, OOD and query openings of the base and helper columns are revealed as computed from the witness. `tests/masking.rs` checks that two witnesses of one statement are both accepted, that another seed gives another C1 root and other salts, and that one seed reproduces its proof; `src/mask.rs` tests that the mask column is seeded, fresh per seed and canonical. The CLI takes the seed from 32 bytes of `/dev/urandom` per proof.

`AirRandomness::Explicit` passes a circuit's own `ProverZk` and salts; configuration 1 as an AIR (`crates/aspis-stark-prover-payment-tests/tests/payment_air.rs`) uses it with the V2 mask column, noise, padding and salts.

## 5. Smallest generic scheme with a stated claim, and what remains per AIR

The generic part offered as-is is section 4. Its claim is limited to the following: the mask column's values and the unopened leaves are independent of the witness (the leaf claim under the random-oracle model for SHA-256); nothing is claimed about the base or helper columns.

The next generic step would be the sumcheck mask for every AIR with a mask column: a fixed rule placing `n (sumcheck_degree + 1)` mask coefficients in the mask column (V2's rule generalises: `n` blocks of `d + 1` coefficient positions, with the rest uniform), a `ZkWeights` implementation of that rule in the verifier core, and the prover's `ProverZk` of it. With it, item 1 would reveal `sum_i p_i(x_i) + eta * C` instead of `eta * C`. It needs `2^n >= n (d + 1)` plus spare positions and a verifier change.

Hiding the base and helper columns needs per-AIR information (which cells are free, how helpers are gated) and a per-AIR argument that the randomised positions cover the revealed functionals, checked at proving time by a rank guard over those positions. The prover has the hook (`ProverZk::guard`, `prove_retrying`); the declaration format and the argument do not exist for general AIRs.
