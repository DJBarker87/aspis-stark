# Aspis-stark AIR description, versions 1 and 2

Changes (newest first):

- 2027-01-01: registration rule S12 (section 5.1, `s12` in `proofs/v2/starkgen/StarkGen/Bytecode/Checks.lean`) separates the seed and opening transcript initialisations from short stream requests, framed absorptions, Merkle nodes, and each other (`Error::ScopeDomains`, discriminant `39`, custom code `0x127`), checked in `validate` (like S11) and `register`.
- 2027-01-01: registration enforces `public_buffer_len(air) <= MAX_PUBLIC_INPUT_BYTES` (`10,239` bytes = Solana `MAX_CPI_INSTRUCTION_DATA_LEN` `10,240` minus 1-byte `TAG_VERIFY` prefix; largest achievable multiple of 4 is `10,236` bytes), rejecting larger buffers with `Error::PublicTypes` (`0x108`). `table_view` and `rowset_len` guard truncated 10/11-byte headers and use checked offset arithmetic.
- 2027-01-01: registration rule S9 (section 5.1) requires the two `LOGUP` helper operands `h_1` and `h_2` to be loaded at an identity opening from two distinct helper columns (`Error::ScopeHelperAlias`, discriminant `38`, custom code `0x126`).
- Version 2 now accepts explicit intervals and active runs with FLAG_PREFIX. Section 3.1.1 specifies the additional flags. Existing encodings and AIR ids remain valid.
- 2027-01-01: rule 14 names the two `Config.WF` conditions `6 <= dF` and `f = n - 4` of the Lean configuration predicate; the derived configuration satisfies both by construction and `register::config_wf` checks them.
- 2027-01-01: **format version 2, one mechanism with three feature flags.** The header word at byte 10 (reserved, 0, in version 1) holds the version-2 feature flags: bit 0 `FLAG_PREFIX` (prefix masking, section 3.1.1), bit 1 `FLAG_LANES` (the `LANES` instruction, section 4.10), bit 2 `FLAG_RUNS` (run-encoded copy tables, section 3.8.1). The features are independent: a version-2 description sets any non-empty subset, and each flag changes only its own part of the format. A version-1 description validates, registers and evaluates exactly as before (same bytes, same AIR id); a version-1 description with a flag or a version-2 form is rejected. So that one AIR has one byte string, version 2 requires at least one flag, `FLAG_LANES` is set exactly when the program has a `LANES`, and `FLAG_RUNS` requires a table (error `Reserved`). The two forms of this change:
  1. *Compiled copy tables* (section 3.8.1). Each LogUp table lists its entries as runs: one 8-byte header `(side, lo, window, cond, cond_pub, count)` followed by `count` 6-byte `(block, tag_delta)` pairs. The run list is the declared link set itself, not a second copy of it: the validator requires the one canonical run list of the entry set (runs strictly increasing in `(side, lo, window, cond, cond_pub)`, blocks strictly increasing inside a run and distinct inside a `(side, lo)` group, counts at least 1 and summing to `n_entries`), so a schedule that differs from the declared links cannot be written, and two byte strings with one link set cannot both validate. The interpreter's LogUp loop adds the block selectors of a run without a branch and tests the entry condition once per run. Added validity rules: those of section 3.8.1 (rule 2).
  2. *`LANES d, m, (r_t, sr_t, gate_t)`* (section 4.10), opcode `0x26`: `d = sum over open terms of sr_t * r_t`, with `sr_t` an `M31` constant or a base or bit public input and gates as for `DOTS`; the five limb sums are accumulated unreduced in 64 bits and reduced once. Validity (rules 3 and 8): `1 <= m <= 255`, gates as for `DOTS`, and the accumulator bound `sum_t (P - 1) * smax_t <= 2^64 - 1`, where `smax_t` is the constant itself, 1 for a bit input and `P - 1` for a base input; with every scalar at its largest constant at most 4 terms fit (`4 (P - 1)^2 < 2^64 < 5 (P - 1)^2`), with bit-input scalars all 255. Degree: the coordinate-wise maximum of the term degrees (section 6). CU ceiling: `LANES_BASE` plus per term `LANES_TERM` (constant scalar) or `LANES_TERM_PUB` (public scalar), a gated term `LANES_SKIP` plus `LANES_GATED - LANES_SKIP` in the gate ledger (section 7, `CU.md`).

  Registration rules S1 to S11 read the same for version 2: a `LANES` output is clean exactly when its registers are (its scalars are never challenges, so a `LANES` cannot reintroduce F1), and S4, S5 and S10 read the entries of the run list. Appendix A describes the two forms and prefix gate for the Lean model.
- 2027-01-01: two Protocol field rules that the verifier core imposes on every proof: `seed_len <= 160` (was 255) and `slot_nodes[0] = slot_nodes[1]`. Rule 5 and rule 9 have their own errors (`ConstantRegister`, `NoPoseidon`, numbered after `DegreeSaturated`). No registered description changes.
- 2027-01-01: registration rules S8 to S11 (sections 5 and 5.1), from the Lean semantics of this format (`proofs/v2/starkgen/BYTECODE.md` section 2, findings F1 to F4): emitted lanes read no challenge and no helper or mask column, and the two `LOGUP` outputs are the last two lanes (S8); the sum term is the fixed mu-combination of the helper sums, and there is no sum term without a table (S9); `LOGUP`'s `hi`, `lo` and `act` are the table's row selectors and an activity covering every entry row (S10); rule 11 rejects a saturated degree (S11). Descriptions that `register` accepted and that violate these rules are rejected (errors `ScopeLanes`, `ScopeSums`, `ScopeSelectors`, `DegreeSaturated`, numbered after `Input`). The byte format is unchanged; the Fibonacci, Poseidon2-chain and payment descriptions keep their bytes, AIR ids, `config_params` and ceilings, and the payment AIR registers.
- 2027-01-01: registration in the proved scope (section 5.1). `validate` checks rules 1 to 13 and no longer calls `config_ok128`; the new entry `register` runs `validate`, the static rules S1 to S7 of the Lean interface (`proofs/v2/starkgen/AIR-LEAN-INTERFACE.md`) and rule 14, `config_ok128`, which is now the exact integer computation of the Lean predicate `Config.ok128` with the M31 atoms (`src/ok128.rs`). Section 5.2 answers the questions of the Lean interface. The byte format, `payment_air()` and `interface::config_params` are unchanged; the payment AIR registers.
- 2027-01-01: limits follow verifier INTERFACE v4: `n + log_blowup <= 28` (was 23) and `n_ch + n + 1 <= 64` (was 30). Descriptions valid before remain valid with the same bytes and AIR id; `payment_air()` and `interface::config_params` are unchanged.
- 2027-01-01: Protocol states the soundness counts of the parametrised Lean model (`proofs/v2/starkgen`): constraint lanes, helper sums, copy links and link degree, checked at registration (rule 13); registration calls the hook `config_ok128` (rule 14). The Protocol fixed part grows from 34 to 41 bytes.
- 2027-01-01: Shape and Protocol carry every field of the solmath-stark verifier `Config` (`crates/solmath-stark/INTERFACE.md`, version 2): extension columns split into C2 and C1 columns, the digit permutation `tau`, the transcript schedule (`pre_c2`, `post_c2`, mask slots), the query and out-of-domain sampler limits, the multiproof capacities, fold arities, proof header and the two domain strings. Challenges are in transcript order; the public input is the concatenation of the pieces handed to the verifier. Limits follow `Config::validate` (`n` even in `8..=20`, at most 255 columns and 4 openings). No description had been registered under the earlier draft.
- 2027-01-01: first version.

This file defines the byte format of an AIR description for the solmath-stark verifier, the constraint bytecode it contains, the meaning of every instruction, the static validity rules checked when an AIR is registered, the static degree bound, and the static compute-unit ceiling. A prover that follows this file produces column evaluations that the interpreter in this crate accepts, and an AIR whose bytes pass `validate` can be evaluated by `evaluate` without any bounds failure.

## 1. Notation

`P = 2^31 - 1`. `M` is the field of integers modulo `P`. `F = M[X]/(X^5 - X - 6)` is the quintic extension used for every register, column evaluation, challenge and result. An element of `M` is lifted to `F` as the constant polynomial. `n` is the base-2 logarithm of the number of trace rows. All multi-byte integers are little-endian and unsigned. `u8`, `u16`, `u32` are 1, 2 and 4 bytes. An `M31` field in the encoding is a `u32` strictly below `P`. An `F` value in a buffer is five `M31` limbs `c0..c4` meaning `c0 + c1 X + c2 X^2 + c3 X^3 + c4 X^4`.

Rows are numbered `0 .. 2^n - 1`. The sumcheck point is `alpha = (alpha_0, ..., alpha_{n-1})` in `F^n`, and `alpha_j` corresponds to bit `n - 1 - j` of the row index, so `alpha_0` is the most significant bit. For a row `r` and a point `x` in `F^n`,

    eq_row(x, r) = prod_{j<n} (b_j ? x_j : 1 - x_j),   b_j = bit (n - 1 - j) of r.

`pack4(a, b, c, d) = a + X b + X^2 c + X^3 d` in `F`.

## 2. Inputs and output of an evaluation

An evaluation of a registered description takes four inputs:

1. the public-input buffer (section 3.4), a byte string; the verifier core passes the public input as a list of pieces, and the buffer is their concatenation;
2. the column evaluations `claims[o][c]` in `F` for every opening `o < n_open` and column `c < n_cols`, where `n_cols = n_base + n_c2 + n_c1`, passed point-major (`claims[o * n_cols + c]`);
3. the sumcheck point `alpha` in `F^n`;
4. the transcript challenges `ch[0 .. n_ch]` in `F`, in transcript row order: rows `0 .. pre_c2` are sampled before the C2 root, row `pre_c2` is the C2-root row, rows up to `pre_c2 + post_c2` follow it, and with mask slots the last challenge is the mask-row challenge. `n_ch = pre_c2 + post_c2 + zk`.

These are the arguments of `ConstraintEvaluator::evaluate` in `crates/solmath-stark/INTERFACE.md`; `interface::evaluate_pieces` in this crate has that convention. The verifier core compares the result with the final sumcheck claim, directly or through the mask when `zk = 1`. A registered AIR is verified with `air_binding = Hash(AIR id)` (section 8), so the AIR id enters the transcript seed before any challenge. With `zk = 1` the verifier core also needs the opening weights (`ZkWeights`) of the boundary claim and the mask point; version 1 of this format does not describe them, and they are supplied with the verifier build (for the payment AIR, `PaymentZk` of configuration 1).

The column evaluation at opening `o` is the multilinear extension `C~` of column `c` (over the `2^n` rows, with the row numbering above) evaluated at the point `pi_o(alpha)`:

| Opening kind | Code | Parameter | `pi(x)` |
|---|---:|---|---|
| identity | 0 | must be 0 | `x` |
| successor | 1 | must be 0 | `s(x)` with carry `c_{n-1} = 1`, then for `j = n-1` down to `0`: `s_j = x_j + c_j - 2 x_j c_j`, `c_{j-1} = x_j c_j` |
| xor | 2 | mask `m`, `1 <= m < 2^n` | `x` with `x_j` replaced by `1 - x_j` for every `j` such that bit `n-1-j` of `m` is 1 |

At a Boolean point `x = bits(r)`, `s(x) = bits(r + 1 mod 2^n)` and the xor opening gives `bits(r XOR m)`. The V2 payment uses identity, successor and xor mask 12.

The program (section 4) writes a list of constraint values `C_0, C_1, ..., C_{k-1}` with `EMIT` and a list of sum terms `S_0, ...` with `EMITSUM`. The result of the evaluation is

    result = eq(zeta, alpha) * sum_{i<k} theta^i C_i  +  sum_j S_j,
    eq(zeta, alpha) = prod_{j<n} (1 - zeta_j - alpha_j + 2 zeta_j alpha_j),
    zeta_j = ch[zc + j],   theta = ch[theta_index].

With FLAG_PREFIX multiply the entire result above, including the sum
terms, by the multilinear extension of the active row indicator. The
implicit half uses `1 - alpha_0`. An explicit interval uses B(A,alpha)
from [SPARSE-MASKING](../solmath-stark/SPARSE-MASKING.md). For disjoint
runs sum B(h,alpha)−B(l,alpha) over [l,h). A successor at h−1 reads h.
Disable that transition explicitly if the relation ends there.

`C_0` carries `theta^0`. Only the value of `result` is defined; the order of field operations inside an instruction is not part of the format, because every operation is exact in `F`.

An evaluation fails only on its run-time inputs: a public-input buffer of the wrong length, a non-canonical limb, or a bit-typed public input that is not 0 or 1 (section 3.4), or `claims`, `alpha` or `ch` of the wrong length. On a description that passed `validate` no other failure is possible.

## 3. Byte layout

A description is the concatenation

    Header (16 bytes) | Directory (32 bytes) | Shape | Protocol | PublicInputs | Constants | Poseidon2 | RowSets | LogUpTables | Program

with no padding and nothing after `Program`.

### 3.1 Header and directory

| Field | Type | Rule |
|---|---|---|
| magic | 8 bytes | `ASPISAIR` |
| version | u16 | 1 or 2 |
| flags | u16 | 0 in version 1; in version 2 a non-empty subset of `FLAG_PREFIX = 1`, `FLAG_LANES = 2`, `FLAG_RUNS = 4`, `FLAG_INTERVAL = 8`, `FLAG_ACTIVE_RUNS = 16`, `FLAG_DECLARED = 32`, subject to section 3.1.1 |
| total_len | u32 | length of the whole description in bytes, `<= 65536` |

The directory holds eight `u32` values: the byte lengths of the sections Shape, Protocol, PublicInputs, Constants, Poseidon2, RowSets, LogUpTables and Program, in that order. Each length equals the number of bytes that the section's own grammar consumes, and `48 + sum of the eight lengths = total_len`.

#### 3.1.1 Prefix masking and author-declared placement

Flag `FLAG_PREFIX` (bit 0 of the flags word at byte 10) is set exactly
when `Desc.masked` is true. It changes the relation, AIR id and opening
weights, and is independent of `FLAG_LANES` and `FLAG_RUNS`. With neither layout flag, `validate` requires the
following in addition to the section rules.

* Set `zk = 1`, `n_c1 = 1`, `mask_col = n_cols - 1` and `n_c2 >= 2`.
  No `LDCOL` or `LDCOLS` may touch the last three columns U, V, D.
* With `N = 2^n`, require all xor masks and copy endpoint rows below
  `N/2` (for run-encoded tables, the rows of the run entries). Require `tau[0] != n/2 - 1` so the high row bit does not
  fix a query channel. Row `N/2` stays available to the successor.
* Put `p = n_open + 1 + ood_points`. Require
  `N/2 - 1 >= 5p + 4 queries` and
  `N >= n (sumcheck_degree + 1) + p - 1 + 4 queries`.
  The prover separately checks rank at the actual challenge values.

The two layout flags require FLAG_PREFIX and exclude one another. They
extend Shape immediately after tau. All endpoints are little-endian u32.

* FLAG_INTERVAL appends A with 0 < A < N and selects [0,A).
* FLAG_ACTIVE_RUNS appends one to eight pairs [l,h), with 0 ≤ l < h < N
  and each h strictly below the next l. The section length gives the
  count. A single run beginning at zero uses FLAG_INTERVAL.

Keep the reserved column rules and D capacity above. Every copy endpoint
must be active. Let t be the least number of trailing zero bits of a
nonzero endpoint. Require each xor mask below 2^t. Remove all active
rows and, when a successor opening exists, each h from the available
padding. At the explicit half always remove h. Require at least
`5p + 4 queries` remaining rows and at least `queries` of them for
each possible value of the base-four digit at tau[0]. This replaces the
implicit half's counts and tau test. The explicit half has the same
semantics as the implicit half and carries a different layout flag.

Registration applies the same scope and numeric checks to the resulting
counts. The prefix semantics require a further Lean refinement. The
protocol field `zk` alone selects only the layout. After validation,
`Air::weights()` selects the zero functional without either masking mode and the
additive mask functional of [ZK-DESIGN.md](../solmath-stark/ZK-DESIGN.md)
with it. The prefix gate multiplies the combined value (section 2) after the
program runs: the program, and so rules S8 to S11 (including S9's fixed
tail), are read on the same bytes with or without the flag; `LANES` reads
registers only, so it cannot load the reserved columns.

FLAG_DECLARED excludes FLAG_PREFIX, FLAG_INTERVAL and FLAG_ACTIVE_RUNS.
It leaves `Desc.masked` false and sets `Desc.declared` to a boundary bitmap
and coefficient placement. The layout uses D and the existing mask slots,
with no extra gate or reserved U,V. The wire grammar and validation rules
are in [OWN-MASK.md](../solmath-stark/OWN-MASK.md#wire-and-registration).
The author supplies the padding sampler and rank guard.

### 3.2 Shape

| Field | Type | Rule |
|---|---|---|
| log_rows `n` | u8 | even, `8 <= n <= 20` |
| n_base | u16 | `>= 1` |
| n_c2 | u16 | `>= 1` |
| n_c1 | u16 | `n_base + n_c2 + n_c1 <= 255` |
| n_open | u8 | `1 <= n_open <= 4` |
| openings | `n_open` x (kind u8, param u32) | table in section 2; opening 0 is identity; no two openings are equal |
| tau | `n / 2` x u8 | a permutation of `0 .. n/2` |

Columns `0 .. n_base` are base-field (M31) columns committed in tree C1; columns `n_base .. n_base + n_c2` are extension (F) columns committed in tree C2; the last `n_c1` columns are extension columns committed in tree C1 after the base lanes. The distinction matters to the commitment and opening in the verifier core; the interpreter treats all evaluations as elements of `F`. `tau` is the digit permutation between coefficient order and row order of the verifier core (`row = OR_d digit_d(j) << 2 tau[d]`); the interpreter does not read it. The section has `8 + 5 n_open + n/2` bytes plus the layout suffix of section 3.1.1.

### 3.3 Protocol

| Field | Type | Rule |
|---|---|---|
| Offset | Field | Type | Rule |
|---:|---|---|---|
| 0 | log_blowup | u8 | `>= 1`, `n + log_blowup <= 28` |
| 1 | queries | u8 | `1 <= queries <= 64` |
| 2 | query_blocks | u8 | `>= 1` |
| 3 | query_draws | u16 | `queries <= query_draws <= 8 query_blocks` |
| 5 | ood_points | u8 | `1 <= ood_points <= 4` |
| 6 | ood_max_attempts | u8 | `>= 1` |
| 7 | sumcheck_degree | u8 | `>= 2` and `>=` the static degree bound of section 6 |
| 8 | pre_c2 | u8 | |
| 9 | post_c2 | u8 | `>= 1`; `n_ch + n + 1 <= 64` |
| 10 | zk | u8 | 0 or 1 |
| 11 | mask_col | u16 | 0 when `zk = 0`; `< n_cols` when `zk = 1` |
| 13 | zc | u16 | `zc + n <= n_ch` |
| 15 | theta_index | u16 | `< n_ch` |
| 17 | slot_nodes | 3 x u16 | each `>= 1`; `slot_nodes[0] = slot_nodes[1]` (C1 and C2) |
| 23 | fold_log_arity | 2 x u8 | both 2 |
| 25 | magic | 8 bytes | proof header magic |
| 33 | variant | u8 | proof header variant |
| 34 | lanes | u16 | the number of `EMIT` instructions |
| 36 | helpers | u16 | twice the total number of helper columns of all `LOGUP` instructions |
| 38 | links | u16 | the number of table entries on producer sides (`side < n_p`), over all tables |
| 40 | link_degree | u8 | the largest `n_lanes` of any table, 0 without tables |
| 41 | seed_len | u16 | `1 <= seed_len <= 160` |
| 43 | seed_domain | `seed_len` bytes | |
| | opening_len | u16 | `1 <= opening_len <= 255` |
| | opening_domain | `opening_len` bytes | |

`n_ch = pre_c2 + post_c2 + zk`. `lanes`, `helpers`, `links` and `link_degree` are the counts `lanes`, `helpers`, `links` and `dLink` of the Lean configuration `StarkGen.Config` (`proofs/v2/starkgen/StarkGen/Config.lean`): the constraint lanes combined by `theta`, the helper sums combined by powers of a second challenge (for one LogUp helper column `h` with activity `act`, the two terms `h` and `(1 - act) h`), the copy links of the two copy trials and the degree of each link polynomial in the tuple challenge. They are stated so that a verifier configuration can be checked against them without reading the program; the interpreter does not read them. For the V2 payment AIR they are 33, 4, 139 and 24. The Lean V2 configuration `StarkGen.v2` has `links = 133`; the payment copy table (`COPY_LINKS_24`) has 139 links (91 unconditional, 8 gated by the variant, 40 gated by an append bit). The two encodings of the payment copy graph differ by six entries; the Lean interface (answer A7) counts every pair including gated ones, and the charge is monotone in `links`, so the payment AIR registers with 139. Every field except `sumcheck_degree`, `zk`, `zc`, `theta_index` and the four counts is read only by the verifier core; together with the Shape section they determine its `Config` field for field (`interface::config_params`), and the rules above are those of `Config::validate`. Section length: `45 + seed_len + opening_len`.

### 3.4 PublicInputs

| Field | Type | Rule |
|---|---|---|
| n_pub | u16 | `<= 4096` |
| types | `n_pub` x u8 | 0 = base, 1 = bit, 2 = extension; every extension input follows every base and bit input |

Because extension inputs come last, input `p` starts at byte `4p` when it is base or bit, and at byte `4 n_small + 20 (p - n_small)` otherwise, where `n_small` is the number of base and bit inputs. The public-input buffer passed to an evaluation is the concatenation of the inputs in order: a base or bit input is one `M31` (4 bytes), and an extension input is one `F` value (20 bytes). Its length must equal the sum of these sizes. Every limb must be below `P`, and a bit input must be 0 or 1. A base or bit input is lifted to `F` when loaded into a register.

### 3.5 Constants

`n_const` (u16, `<= 4096`) followed by `n_const` values of type `M31`. The constant pool is read by `DOTS` (section 4.6).

### 3.6 Poseidon2

`present` (u8, 0 or 1). If `present = 1` it is followed by the width-24 Poseidon2 parameters, all `M31` except the shifts:

| Field | Type |
|---|---|
| rc_initial | 4 x 24 M31 (external round constants of full rounds 0..3) |
| rc_final | 4 x 24 M31 (external round constants of full rounds 4..7) |
| rc_internal | 22 M31 (partial round constants) |
| shifts | 23 u8, each `<= 32` |

The external linear layer `E` is the Plonky3 width-24 layer: each group of four lanes `(a, b, c, d)` is mapped by the circulant `M4` with rows `(2,3,1,1), (1,2,3,1), (1,1,2,3), (3,1,1,2)`, and then every lane `i` receives the sum over the six groups of the `(i mod 4)`-th output of `M4`. The internal linear layer `I` maps `s` to `s'_0 = S - 2 s_0` and `s'_i = S + 2^{shifts[i-1]} s_i` for `i >= 1`, where `S = sum_i s_i`. The S-box is `x^5`. With the V2 constants (Plonky3 0.6.1 `default_mersenne31_poseidon2_24`, shifts `0, 1, ..., 22`) the permutation is `E`, four full rounds with `rc_initial`, 22 partial rounds with `rc_internal`, four full rounds with `rc_final`, where a full round is `s_i <- (s_i + rc_i)^5` for all lanes followed by `E`, and a partial round is `s_0 <- (s_0 + rc)^5` followed by `I`.

### 3.7 RowSets

`n_sets` (u8, `<= 16`) followed by `n_sets` row sets. A row set is

| Field | Type | Rule |
|---|---|---|
| nl | u8 | `nl <= n`, `nl <= 10`, `n - nl <= 10` |
| n_groups | u8 | `1 <= n_groups <= 64` |
| groups | `n_groups` x Group | |

and a group is `n_lo` (u8, `>= 1`), `lo` (`n_lo` x u8, strictly increasing, each `< 2^nl`), `n_hi` (u16, `>= 1`), `hi` (`n_hi` x u16, strictly increasing, each `< 2^(n-nl)`). Groups are in strictly increasing lexicographic order of their `lo` lists (a proper prefix sorts first), and no row `hi * 2^nl + lo` belongs to two groups. The rows of the set are the union over the groups of `{hi * 2^nl + lo : hi in hi_list, lo in lo_list}`.

### 3.8 LogUpTables

`n_tables` (u8, `<= 4`) followed by `n_tables` tables. A table is

| Field | Type | Rule |
|---|---|---|
| n_p | u8 | producer sides, `1 <= n_p <= 4` |
| n_c | u8 | consumer sides, `1 <= n_c <= 4` |
| nl | u8 | `nl <= n`, `nl <= 10`, `n - nl <= 10` |
| n_lanes | u8 | `1 <= n_lanes <= 64` |
| tag_base | M31 | |
| n_windows | u8 | `1 <= n_windows <= 64` |
| windows | `n_windows` x (kind u8, a u8, b u8) | see below |
| n_entries | u16 | `1 <= n_entries <= 4096` |
| entries | `n_entries` x Entry | strictly increasing in `(side, lo, block)`; at most 256 entries share a `(side, lo)` pair |

A window `w` stands for the lanes `start_w .. start_w + len_w`. Kind 0 (direct) has `start = a`, `len = b`, `b >= 1`, `a + b <= n_lanes`. Kind 1 (concatenation) has `a < w`, `b < w`, `start_b = start_a + len_a`, and then `start_w = start_a`, `len_w = len_a + len_b`; every window satisfies `len_w <= 64`. Other kinds are invalid.

An entry is 12 bytes:

| Field | Type | Rule |
|---|---|---|
| side | u8 | `< n_p + n_c`; sides `0 .. n_p` are producers, `n_p .. n_p + n_c` consumers |
| block | u16 | `< 2^(n-nl)` |
| lo | u8 | `< 2^nl` |
| tag_delta | u32 | `< 2^24`, and `tag_base + tag_delta < P` |
| window | u8 | `< n_windows` |
| cond | u8 | 0 = always, 1 = when the public bit is 1, 2 = when the public bit is 0 |
| cond_pub | u16 | 0 if `cond = 0`; otherwise the index of a bit-typed public input |

Entry `e` describes row `block * 2^nl + lo` on side `side`, carrying the fingerprint `tag_base + tag_delta + W_window(lambda)` and the weight 1 when its condition holds and 0 otherwise.

#### 3.8.1 Version 2: entries as runs

In a version-2 description with `FLAG_RUNS` the field `entries` of every table is replaced by `n_runs` (u16) and the runs; `n_entries` stays and counts entries. A run is an 8-byte header followed by `count` entries of 6 bytes:

| Field | Type | Rule |
|---|---|---|
| side | u8 | as the entry field |
| lo | u8 | as the entry field |
| window | u8 | as the entry field |
| cond | u8 | as the entry field |
| cond_pub | u16 | as the entry field |
| count | u16 | `>= 1` |
| then `count` x (block u16, tag_delta u32) | | each as the entry field; blocks strictly increasing inside the run |

The run stands for the `count` entries `(side, block_i, lo, tag_delta_i, window, cond, cond_pub)`. Rules: `1 <= n_runs <= n_entries`; runs strictly increasing in `(side, lo, window, cond, cond_pub)`; the counts sum to `n_entries`; within one `(side, lo)` group (consecutive runs with equal `side` and `lo`) no block occurs twice and the group holds at most 256 entries; every entry satisfies the entry rules of section 3.8; the table ends after the last run. The entry set of the table is the union of the runs' entries; it satisfies exactly the version-1 rules (entries distinct in `(side, lo, block)`, at most 256 per `(side, lo)`), and every such entry set has exactly one run list (sort by `(side, lo, window, cond, cond_pub, block)`, one run per maximal stretch with equal `(side, lo, window, cond, cond_pub)`; `air::compile_runs` computes it). The meaning of `LOGUP` (section 4.8) is defined over the entry set and does not depend on the encoding.

### 3.9 Program

| Field | Type | Rule |
|---|---|---|
| n_regs | u16 | `2 <= n_regs <= 1024` |
| n_instr | u16 | `1 <= n_instr <= 8192` |
| code | instructions | exactly `n_instr` instructions, and the section ends after the last one |

Instructions are encoded as an opcode byte followed by the operand fields listed in section 4, with no alignment.

## 4. Bytecode

The register file holds `n_regs` elements of `F`. Register 0 always holds 0 and register 1 always holds 1; neither is ever written. Every other register starts undefined and becomes defined when an instruction writes it. Operand names: `d` destination register, `a b c e s acc` source registers (all u16). A block operand `x[0..m]` means registers `x, x+1, ..., x+m-1`.

A scalar reference `sr` (u32) names an element of `M`: if `sr < P` it is the constant `sr`; if `sr = 0x8000_0000 + p` it is the base or bit public input `p`. Every other value is invalid. A scalar block reference `br` (u32) names `k` consecutive elements of `M`: if `br < 0x8000_0000` it is the constant pool entries `br .. br + k`; if `br = 0x8000_0000 + p` it is the public inputs `p .. p + k`, all of base or bit type.

### 4.1 Arithmetic

| Op | Code | Operands | Effect |
|---|---:|---|---|
| ADD | 0x01 | d a b | `d = a + b` |
| SUB | 0x02 | d a b | `d = a - b` |
| MUL | 0x03 | d a b | `d = a * b` |
| SQR | 0x04 | d a | `d = a^2` |
| MULC | 0x05 | d a k:u32 | `d = k a`, `k < P` |
| ADDC | 0x06 | d a k:u32 | `d = a + k`, `k < P` |
| FMA | 0x07 | d a b c | `d = a * b + c` |
| SQSUB | 0x08 | d a | `d = a^2 - a` |
| PACK4 | 0x09 | d a b c e | `d = pack4(a, b, c, e)` |
| PMA | 0x0A | d acc s a b c e | `d = acc + s * pack4(a, b, c, e)` |
| SUM | 0x0B | d m:u8 r_1..r_m (u16 each) | `d = r_1 + ... + r_m`, `1 <= m` |
| LINC | 0x0C | d m:u8 then m x (r:u16, sr:u32) | `d = sum_t sr_t r_t`, `1 <= m` |

### 4.2 Loads

| Op | Code | Operands | Effect |
|---|---:|---|---|
| LDCOL | 0x10 | d col:u16 open:u8 | `d = claims[open][col]` |
| LDCOLS | 0x11 | d col:u16 m:u16 open:u8 | `d[i] = claims[open][col + i]` for `i < m`, `m >= 1` |
| LDPUB | 0x12 | d p:u16 | `d =` public input `p` (lifted if base or bit) |
| LDCH | 0x13 | d i:u16 | `d = ch[i]` |
| LDCHS | 0x14 | d i:u16 m:u16 | `d[t] = ch[i + t]` for `t < m`, `m >= 1` |
| LDK | 0x15 | d k:u32 | `d = k`, `k < P` |

### 4.3 Public-input operations

| Op | Code | Operands | Effect |
|---|---:|---|---|
| MULP | 0x18 | d a p:u16 | `d = a * pub[p]`, `p` base or bit |
| SEL | 0x19 | d p:u16 a b | `d = a` if `pub[p] = 1`, else `d = b`; `p` bit |

### 4.4 Output

| Op | Code | Operands | Effect |
|---|---:|---|---|
| EMIT | 0x1C | a | append `a` to the constraint list `C` |
| EMITSUM | 0x1D | a | append `a` to the sum-term list `S` |

### 4.5 Selectors

| Op | Code | Operands | Effect |
|---|---:|---|---|
| SELPROD | 0x20 | d first:u8 len:u8 | for `i < 2^len`: `d[i] = prod_{j<len} (b_j ? alpha_{first+j} : 1 - alpha_{first+j})`, `b_j` = bit `len-1-j` of `i`; `1 <= len <= 10`, `first + len <= n` |
| ROWSEL | 0x21 | d r:u32 | `d = eq_row(alpha, r)`, `r < 2^n` |
| SELSUM | 0x22 | d set:u8 hi:u16 lo:u16 | `d = sum_g (sum_{h in hi_g} hi[h]) * (sum_{l in lo_g} lo[l])` over the groups of row set `set`; reads `hi[0..2^(n-nl)]` and `lo[0..2^nl]` |

When `hi` and `lo` are the outputs of `SELPROD hi 0 (n-nl)` and `SELPROD lo (n-nl) nl`, `hi[h] * lo[l] = eq_row(alpha, h * 2^nl + l)` and `SELSUM` is the sum of `eq_row(alpha, r)` over the rows `r` of the set.

### 4.6 Scalar dot block

| Op | Code | Operands |
|---|---:|---|
| DOTS | 0x23 | d m:u8 k:u8 flags:u8 then m x (src:u16, br:u32, gate:u8, gate_pub:u16) |

`1 <= m`, `1 <= k <= 16`, `flags` is 0 or 1. Term `t` is open when `gate_t = 0`, or `gate_t = 1` and `pub[gate_pub_t] = 1`, or `gate_t = 2` and `pub[gate_pub_t] = 0`; `gate_pub_t` is 0 when `gate_t = 0` and otherwise names a bit input. Writing `beta_t[i]` for the `i`-th element of the scalar block `br_t` (of size `k`):

    d[i] = sum_{t open} src_t * beta_t[i]     for i < k,
    d[k] = sum_{t open} src_t                 if flags = 1.

### 4.7 Poseidon2 round block

| Op | Code | Operands |
|---|---:|---|
| POS2 | 0x24 | d z:u16 s:u16 x:u16 u:u16 blk:u16 loc:u16 rate:u8 |

Requires the Poseidon2 section. Reads `z[0..24]` (state at the current row), `s[0..24]` (state at the next row), `x[0..24]` (the absorption row), `u[0..3]` (partial-round witnesses), `blk` (block selector) and `loc[0..16]` (local-row selectors); `rate <= 24`; writes `d[0..7]`. With `RC_I = rc_initial`, `RC_F = rc_final`, `RC = rc_internal`, `sb(y) = y^5`, a full step with weights `c` means `t_i <- sb(t_i + c_i)` for every lane followed by `E`:

* leading: `t = z`; `t_i += x_i` for `i < rate`; `t = E(t)`; full step with `c = RC_I[0]`; full step with `c = RC_I[1]`.
* full: `t = z`; full step with `c_i = loc[1] RC_I[2][i] + loc[9] RC_F[0][i] + loc[10] RC_F[2][i]`; full step with `c_i = loc[1] RC_I[3][i] + loc[9] RC_F[1][i] + loc[10] RC_F[3][i]`.
* quad: `q_j = sum_{m<4} loc[2+m] RC[4m + j]` for `j < 4`; `t = z`; `t_0 = sb(t_0 + q_0)`, `t = I(t)`, `r_1 = u_0 - t_0`; `t_0 = sb(u_0 + q_1)`, `t = I(t)`, `r_2 = u_1 - t_0`; `t_0 = sb(u_1 + q_2)`, `t = I(t)`, `r_3 = u_2 - t_0`; `t_0 = sb(u_2 + q_3)`, `t = I(t)`.
* double: `e = sum_{m<3} loc[6+m] RC[16 + 2m]`, `o = sum_{m<3} loc[6+m] RC[17 + 2m]`; `t = z`; `t_0 = sb(t_0 + e)`, `t = I(t)`; `t_0 = sb(t_0 + o)`, `t = I(t)`.

With `w_lead = loc[0]`, `w_full = loc[1] + loc[9] + loc[10]`, `w_quad = loc[2] + ... + loc[5]`, `w_dbl = loc[6] + loc[7] + loc[8]`, and `P_g(v) = pack4(v_{4g}, v_{4g+1}, v_{4g+2}, v_{4g+3})`:

    d[g] = blk * sum_{kind} w_kind * (P_g(s) - P_g(t_kind))    for g < 6,
    d[6] = blk * w_quad * pack4(r_1, r_2, r_3, 0).

This is the V2 sixteen-row block: local row 0 holds the input and the absorption adds lanes of the row that `x` refers to, local rows 1, 9 and 10 carry two full rounds each, rows 2 to 5 four partial rounds each with three committed witnesses, rows 6 to 8 two partial rounds each, and row 11 holds the output.

### 4.8 LogUp copy check

| Op | Code | Operands |
|---|---:|---|
| LOGUP | 0x25 | d tbl:u8 k:u8 z:u16 hi:u16 lo:u16 act:u16 then k x (lambda:u16, chi:u16, h:u16) |

`tbl < n_tables`, `1 <= k <= 4`. Reads `z[0..n_lanes]`, `hi[0..2^(n-nl)]`, `lo[0..2^nl]`, `act`, and for each `j < k` the registers `lambda_j`, `chi_j`, `h_j`; writes `d[0..k]`. For challenge `lambda`, the window value is

    W_w(lambda) = sum_{i < len_w} lambda^{i+1} z[start_w + i].

For each side `sigma`, with `rho(e) = hi[e.block] * lo[e.lo]` and `[cond(e)]` equal to 1 when the entry's condition holds and 0 otherwise,

    v_sigma = sum_{e on side sigma} rho(e) * (tag_base + e.tag_delta + W_{e.window}(lambda)),
    w_sigma = sum_{e on side sigma} rho(e) * [cond(e)],
    delta_sigma = chi - v_sigma.

With `D_P = prod_{sigma < n_p} delta_sigma`, `N_P = sum_{sigma < n_p} w_sigma prod_{tau < n_p, tau != sigma} delta_tau`, and `D_C`, `N_C` the same over the consumer sides,

    d[j] = act * D_P * D_C * (D_P * (h_j * D_C + N_C) - D_C * N_P)

using `lambda_j`, `chi_j` and `h_j`. On a Boolean row where `act = 1` and no `delta` vanishes, `d[j] = 0` exactly when `h_j = sum_P w/delta - sum_C w/delta`, so the helper column carries the LogUp running difference and the sumcheck term `EMITSUM` of its (weighted) sum closes the copy argument.

### 4.10 Weighted lane sum (version 2)

| Op | Code | Operands |
|---|---:|---|
| LANES | 0x26 | d m:u8 then m x (r:u16, sr:u32, gate:u8, gate_pub:u16) |

Valid only in a version-2 description with `FLAG_LANES`. `1 <= m <= 255`. `sr_t` is a scalar reference (below `P`: the constant; `pub_ref(p)`: the value of the base or bit input `p`); gates are those of `DOTS`: term `t` is open when `gate_t = 0`, or `gate_t = 1` and `pub[gate_pub_t] = 1`, or `gate_t = 2` and `pub[gate_pub_t] = 0`, and `gate_pub_t = 0` when `gate_t = 0`.

    d = sum_{t open} sr_t * r_t.

Accumulator bound (validity): with `smax_t = sr_t` for a constant, 1 for a bit input and `P - 1` for a base input, `sum_{t < m} (P - 1) * smax_t <= 2^64 - 1`. Each limb of `r_t` is below `P`, so every limb sum `sum_t sr_t * r_t[i]` over the open terms stays below `2^64`, and the interpreter reduces it once. The largest term count that fits for the worst-case operands (every scalar the largest constant `P - 1`, or every scalar a base input) is 4; for bit-input scalars it is 255 (`255 (P - 1) < 2^64`).

## 5. Static validity rules

`validate` accepts a byte string exactly when rules 1 to 13 hold; each has rejecting tests in `tests/negative.rs`. These rules make a description a valid AIR for the interpreter. Registration (section 5.1) adds rules S1 to S10 and 14.

1. Framing: the magic, version, flags and `total_len` are as in 3.1; `total_len` equals the byte length; every directory length equals the length its section's grammar consumes.
2. Every field rule in sections 3.2 to 3.9 holds, including every ordering, distinctness and range rule, every `M31` below `P`, and every reserved or unused field equal to 0.
3. Every instruction has a known opcode of the description's version (`LANES` only in version 2) and its operands fit inside the Program section.
4. Every register operand is below `n_regs`; every block operand `x[0..m]` satisfies `x + m <= n_regs`.
5. No instruction writes register 0 or 1.
6. No instruction reads a register before some earlier instruction wrote it (registers 0 and 1 are always defined).
7. An instruction with more than one output register (`LDCOLS`, `LDCHS`, `SELPROD`, `DOTS`, `POS2`, `LOGUP`) has an output block disjoint from all of its input registers.
8. Column indices are below `n_cols`, opening indices below `n_open`, challenge indices below `n_ch`, public indices below `n_pub` and of the type the instruction requires, row set indices below `n_sets`, table indices below `n_tables`, constant-pool blocks inside the pool, rows below `2^n`.
9. `POS2` appears only when the Poseidon2 section is present.
10. The program emits at least one constraint and at most 1024 constraints and at most 64 sum terms.
11. `sumcheck_degree` is at least the degree bound of section 6, and no coordinate of the constraint degree or the sum-term degree of section 6 equals 255 (S11). `validate` keeps degrees as saturating 8-bit counts, so a computed 255 stands for every true degree from 255 up; such a description is rejected (`DegreeSaturated`, checked after every other rule).
12. The static CU ceiling of section 7 is at most 1,400,000.
13. `lanes`, `helpers`, `links` and `link_degree` equal the counts of section 3.3 computed from the program and the tables.

Rules 4 to 8 make every register, column, challenge, public, constant, table and row access of the interpreter in range, so an evaluation of a valid description cannot fail except on its run-time inputs (section 2).

### 5.1 Registration checks

`register` accepts a byte string exactly when `validate` accepts it and rules S1 to S10, 14 and 15 hold. S1 to S7 are the static rules of `proofs/v2/starkgen/AIR-LEAN-INTERFACE.md` section 3, used by the parametrised Lean model; S8 to S12 are the rules `s8` to `s12` of `proofs/v2/starkgen/StarkGen/Bytecode/Checks.lean` (S11 is part of rule 11, and S12 is checked at the end of `validate`); rule 14 is the model's numeric 128-bit check. Each of S1 to S5, S8 to S10 and 14 has rejecting tests in `tests/register.rs`, with descriptions that `validate` accepts; S11 and S12 are rejected by `validate` and `register` in the same file. `tests/register.rs` (`s8_s11_differential`) and `aspis-stark-air-payment-tests/tests/payment_scope.rs` (source repository; not included here) compare `register` with a transcription of the Lean predicates (`tests/common/lean_scope.rs`) on randomly mutated descriptions. "Identity opening" means an opening of kind identity.

- **S1 (shape).** `zk = 1`, `n_c1 = 1` and `mask_col = n_base + n_c2` (the last column): base columns, then helper (C2) columns, then the mask column.
- **S2 (outputs).** `helpers <= 64`. (`1 <= lanes <= 1024` is rule 10.)
- **S3 (challenge roles).** `pre_c2 = 4`, `theta_index = 4`, `zc = 5` and `post_c2 + zk = n + 3`, so `n_ch = n + 7`: rows 0 to 3 are the two copy pairs `(lambda_1, chi_1, lambda_2, chi_2)`, row 4 is theta (the C2-root row), rows 5 to `n + 4` are zeta, row `n + 5` is mu and row `n + 6` is the mask-row challenge eta. Repetition `j` of the `LOGUP` instruction reads `lambda_j` and `chi_j` from registers last written by `LDCH`/`LDCHS` of challenges `2j` and `2j + 1`.
- **S4 (copy argument).** At most one table. With a table, exactly one `LOGUP` instruction, with `k = 2`; every window register `z[i]`, `i < n_lanes`, was last written by `LDCOL`/`LDCOLS` of a base column (`col < n_base`) at an identity opening; every helper register `h_j` was last written by `LDCOL`/`LDCOLS` of a helper column (`n_base <= col < n_base + n_c2`) at an identity opening; both outputs `d[0]` and `d[1]` are `EMIT`ted while they still hold the `LOGUP` values. The entries pair up: every `tag_delta` occurs on exactly one producer entry (`side < n_p`) and exactly one consumer entry, so `links` counts the pairs.
- **S5 (conditions).** The two entries of a pair have the same `cond` and `cond_pub`.
- **S6 (degrees).** No check beyond rules 11 and 13: the model charges `sumcheck_degree`, `links` and `link_degree` as declared.
- **S7 (field).** `links < 2^31 - 1`; rules 2 and 8 bound the entries by 4 tables of 4096, so no valid description violates it, and `register` keeps the check.

Rules S8 to S10 read registers by the last instruction that wrote them. A register is *clean* when that instruction is `LDCOL`/`LDCOLS` of a base column (`col < n_base`, at any opening), `SELPROD`, `LDPUB`, `LDK`, `ROWSEL`, or any other instruction (`SELSUM` included) whose input registers are all clean; registers 0 and 1 are clean. `LDCH`/`LDCHS` outputs are never clean; a `LOGUP` output is not clean. "The `SELPROD` blocks of split `nl`" are the registers `hi + i`, `i < 2^(n - nl)`, each last written as output `i` of `SELPROD · 0 (n - nl)`, and `lo + i`, `i < 2^nl`, each last written as output `i` of `SELPROD · (n - nl) nl`.

- **S8 (lanes).** Without a table every `EMIT`ted register is clean. With a table there are at least two `EMIT`s, every `EMIT` but the last two is of a clean register, and the last two `EMIT` the `LOGUP` outputs `d[0]` and `d[1]`, in that order, while they hold them. Consequently no lane reads theta, zeta, mu, eta, a copy challenge outside `LOGUP`, a helper column or the mask column (finding F1: a lane `-theta y` followed by `y` cancels inside the theta-combination).
- **S9 (sum term).** Without a table there is no `EMITSUM`. With a table the program ends with exactly the seven instructions `LDCH m (n + 5); SQR m2 m; SUB na 1 act; FMA c m2 na m; FMA hc m2 h_2 h_1; MUL s c hc; EMITSUM s`, where `act`, `h_1`, `h_2` are the `LOGUP` operands, no other instruction is an `EMITSUM`, `act`, `h_1`, `h_2` differ from `m`, `m2`, `na`, `c`, `hc`, and `m2 != m`, `na != m`, `na != m2`, `c != m2`, `hc != c`, and no instruction between the `LOGUP` and these seven writes `act`, `h_1` or `h_2`. In addition, the two `LOGUP` helper operands `h_1` and `h_2` must be loaded at an identity opening from two distinct helper columns (`n_base <= col(h_1) < n_base + n_c2`, `n_base <= col(h_2) < n_base + n_c2`, `col(h_1) != col(h_2)`); otherwise registration fails with `Error::ScopeHelperAlias` (custom code `0x126`). The sum term is then `mu h_1 + mu^2 (1 - act) h_1 + mu^3 h_2 + mu^4 (1 - act) h_2` (finding F2: without it the LogUp balance is not checked). Of the two implementations proposed in `BYTECODE.md`, `register` checks the fixed instruction sequence rather than having the interpreter append the term: the evaluation semantics, the prover and the payment AIR's bytes stay as they are.
- **S10 (selectors and activity).** At the `LOGUP`, with `nl` the table's split, `hi` and `lo` are the `SELPROD` blocks of split `nl`; `act` is register 1, or was last written by `SELSUM set hi' lo'` where row set `set` has split `nl`, contains the row `block * 2^nl + lo` of every table entry, and at that `SELSUM` the blocks `hi'`, `lo'` were the `SELPROD` blocks of split `nl`; every window register `z[i]` is clean (finding F3: `act = 0` voids the copy check). A later write to any one register of the `hi` or `lo` block breaks S10.
- **S11 (degrees).** Rule 11 as stated in section 5 (finding F4: a sum term `x^256` had the computed degree 255).
- **S12 (transcript domains).** `1 <= seed_len <= 160` and `5 <= opening_len <= 255`. Let `p` be the byte length of the public-input buffer (`4 n_small + 20 (n_pub - n_small)`), `S_b = seed_len + 69 + p` (AIR-bound seed length), `S_u = seed_len + 37 + p` (unbound seed length), `O = opening_len + 33` (opening initialisation length), `t_b` the first two bytes of `seed_domain || [1]`, `t_u` the first two bytes of `seed_domain || [0]`, and `t_o` the first two bytes of `opening_domain`. Every initialisation length (`S_b`, `S_u`, `O`) must exceed 37 (separating it from 33- to 37-byte short stream requests and OOD advances), must not equal any framed absorption length in `{39, 71, 59, 39 + 20 sumcheck_degree, 39 + 20 (n_open + 1) n_cols, 38 + 20 ood_points n_cols, 78, 278, 310, 38 + 40 * 2^(n - 4), 38, 118}`, and must not match `(length, prefix)` of any Merkle node: parent `(66, [0x52, 2])`, C1 leaf `(34 + 16 n_base + 80 n_c1, [0x10, 0x71])`, C2 leaf `(34 + 80 n_c2, [0x10, 0xf1])`, or folded leaf `(194, [0x10, 0x72])`. Neither `(S_b, t_b)` nor `(S_u, t_u)` may equal `(O, t_o)`. Checked after all prior rules of `validate`; violations fail with `Error::ScopeDomains` (discriminant `39`, custom code `0x127`).
- **14.** `config_ok128(description)` holds: `Config.ok128 (Config.withM31 cfg)` of `proofs/v2/starkgen/StarkGen/Registration.lean`, for the model configuration `cfg` built from the description: `n = log_rows`, `cols = n_cols`, `base = n_base`, `dR = sumcheck_degree`, `lanes`, `helpers`, `links`, `dLink = link_degree`, `openings = n_open + zk`, `k = ood_points`, `q = queries`, and the geometry derived from `n` and `log_blowup` as in `AIR-LEAN-INTERFACE.md` section 4 (`dO = 2^n`, `N_0 = 2^(n + log_blowup)`, `N_1 = N_0/4`, `N_2 = N_1/4`, `d_1 = 2^n/4 - 1`, `d_2 = 2^n/16 - 1`, `dF = 6`, `f = n - 4`; `T_0` least with `121 dO N_0 <= 100 T_0^2`, `T_2 = ceil(T_0/16)`, `T_1 = 4 T_2`; `K_i = ceil(1331 D_i N_i^2 / (3 d_i))` with `D_0 = 1`, `D_1 = D_2 = 3`, `d_0 = dO`; `L = floor(N_0 (T_0 - dO) / (T_0^2 - N_0 dO))`). The predicate is the conjunction of `Config.WFc` (which includes `6 <= dF` and `f = n - 4`; the derivation above sets both, and `register::config_wf` checks them explicitly), `T_1 - 1 <= N_1`, `q <= T_1 - 1`, `0 < N_1` and `upper <= 2^-128`, where `upper` is the sum of the fifteen transcript charges with the query charge replaced by `((T_1 - 1)/N_1)^q`, and the atoms are `a = A/2^256` with `A = ceil(2^256/p^5)`, `b = a^2`, `c = A/(2^256 - p A)`. `src/ok128.rs` decides `upper <= 2^-128` in integers after multiplying both sides by `(2^256 - p A)^k 2^M`; an intermediate over 3072 bits rejects. `tests/ok128.rs` checks the derived `L`, `T_0`, `T_1`, `T_2` and the integer part of the bits against the six rows of the table in `proofs/v2/starkgen/STARKGEN.md` at 30, 70 and 100 columns, and `StarkGen.v2` (133 bits). By this bound the payment AIR's configuration (139 links) is below `2^-133`.
- **15 (Solana CPI public-input bound).** `public_buffer_len(air) = 4 (n_base_pub + n_bit_pub) + 20 n_ext_pub <= MAX_PUBLIC_INPUT_BYTES` (`10,239` bytes = Solana `MAX_CPI_INSTRUCTION_DATA_LEN` `10,240` minus the 1-byte `TAG_VERIFY` opcode prefix; largest achievable multiple of 4 is `10,236` bytes). Larger buffers cannot be passed to `VERIFY` over CPI and are rejected by `register` with `Error::PublicTypes` (`0x108`). This makes Rust registration strictly narrower than the Lean bytecode predicate (which bounds only `n_pub <= 4096`), preserving all Lean soundness theorems for every registered description.

### 5.2 Answers to the questions of the Lean interface

- **A1.** Yes, as read: theta is the C2-root row (`theta_index = pre_c2 = 4`), zeta follows (rows 5 to `n + 4`), then mu (row `n + 5`), then the mask-row challenge eta (row `n + 6`, the ZK challenge). S3 fixes this layout. The interpreter reads theta and zeta through `theta_index` and `zc`; mu is loaded by the program (the payment AIR loads row 15); eta is read only by the verifier core.
- **A2.** No. One table and one `LOGUP` instruction is the proved scope (S4). The format admits up to four tables for AIRs outside it.
- **A3.** Yes. Each entry names its own window; `link_degree` is the largest `n_lanes` of the table, which bounds every window on either side.
- **A4.** No. `zk = 0` is a valid AIR for the interpreter but outside the proved scope (S1).
- **A5.** (Superseded by S9, which fixes the sum term.) The format does not restrict `EMITSUM` terms for AIRs outside the proved scope; `helpers` counts the helper sums, not the `EMITSUM` instructions. In the payment AIR the one sum term is `mu h_1 + mu^2 (1 - act) h_1 + mu^3 h_2 + mu^4 (1 - act) h_2`, the mu-combination of the four helper sums, each of which an honest trace makes zero on the hypercube. A description whose sum term carries a nonzero public value is a valid AIR but not one that the model's `ValidRows` describes.
- **A6.** No. S4 requires window registers to come from base columns at an identity opening.
- **A7.** The payment AIR declares `links = 139`, the producer entries of `COPY_LINKS_24` counted with the gated ones. It registers with 139 (rule 14 holds, the copy charge being far below the query charge); the V2 instantiation `StarkGen.v2` keeps 133.


## 6. Degree bound

For each register the validator keeps a vector `deg[0..n]` bounding the degree of the register's value as a polynomial in each coordinate `alpha_j`. Constants, public inputs and challenges have degree 0. `LDCOL` of an identity or xor opening has degree 1 in every coordinate; of the successor opening, degree `j + 1` in `alpha_j`. `SELPROD` outputs have degree 1 in the coordinates `first .. first + len` and 0 elsewhere; `ROWSEL` degree 1 everywhere. Addition, subtraction, `SUM`, `LINC`, `LANES`, `SEL`, `PACK4` and the window sums take the coordinate-wise maximum; multiplication adds; `SQR` doubles; `SQSUB` doubles; the S-box multiplies by 5; `E` and `I` give every lane the maximum over all lanes. `POS2`, `SELSUM`, `DOTS` and `LOGUP` follow their definitions in section 4 with these rules. Degrees saturate at 255. The bound is

    max_j (max( deg_eq_j + max_i deg(C_i)_j , max_t deg(S_t)_j ) + gate_j),
    deg_eq_j = 1,   gate_j = 1 if FLAG_PREFIX is set and j < n−t, otherwise 0,

where t is defined in section 3.1.1 and equals n−1 for the implicit half. The bound must not exceed `sumcheck_degree`. For the V2 payment AIR the bound is 27, the degree of the V2 sumcheck round polynomials.

## 7. Static compute-unit ceiling

For an explicit active set add an estimated `500 + 400 n` CU for each
nonzero endpoint to the original cost below. See the instruction
profiles in [SPARSE-MASKING](../solmath-stark/SPARSE-MASKING.md).

`cu_ceiling(desc)` is the sum of a setup and epilogue term (`SETUP + EQ_TERM n` plus a per-input cost of the public-input decoding, plus `MASK_GATE = 500` with `FLAG_PREFIX`), one term per instruction depending on its opcode, operand counts and the form of its scalars (constant or public input), the per-table and per-row-set terms of the macro-instructions, and the gate ledger: a gated `DOTS` or `LANES` term is charged its closed cost in its instruction and its further open cost to its bit input under the gate value that opens it, and for each bit input the ceiling adds the larger of the two totals (the costlier value of that bit). `cu::instruction_cost(air, i)` is the ceiling of instruction `i` alone with every gated term open. The coefficients are the largest cost measured on sBPF v3 over both overflow-check settings and adversarial operands, plus 3 per cent; their values and the measurements are in `CU.md`, and `src/cu.rs` is the reference implementation. The verifier program charges the opening weights of the prefix mask separately (`mask_cost`). A description whose ceiling exceeds 1,400,000 is rejected.

## 8. Canonical encoding and AIR identifier

The grammar above has no optional fields, no padding, no alternative integer widths and fixed section order, every set-like list has a required strict order, every unused field is 0, and every `M31` is below `P`. A structured description therefore has exactly one byte string, and `validate` accepts only byte strings for which `encode(decode(bytes)) = bytes`. The AIR identifier is `SHA-256` of the whole description.

## Appendix A. Semantics of the version-2 additions for the Lean model

Written against the version-1 semantics of `proofs/v2/starkgen/StarkGen/Bytecode/` (`Syntax.lean`, `Eval.lean`, `Checks.lean`). Each item says what to add to `Description`, `Instr`, `step`, `reads`, `writes`, `outDeg`, `walkGood` and the S8 to S10 walk.

**Flags.** `Description` gains the three Booleans `masked`, `lanesOk` and `runs`, each implying `version = 2`; version 2 requires one of them; `lanesOk` holds exactly when the code has a `lanes` (A.3); `runs` changes only the byte encoding (A.2) and requires a table.

**Prefix flag.** `masked → version = 2`.
Apply section 3.1.1 in the validator, the section 2 gate after combining
the lanes, and the section 6 degree increment. The copy relation and
helper sums range over the active set. Represent the layout by the implicit
half, an endpoint or a list of endpoint pairs. The additional C2 columns
have no sum obligations.

**A.1 Version.** `Description` gains `version : Fin 3` (1 or 2). A `Description` decoded from a version-1 byte string has `version = 1`, no flag and no `lanes` instruction (`validOk` adds `¬ d.lanesOk → ∀ i ∈ d.code, i.isV1`).

**A.2 Tables.** Nothing changes in `Table` or `Entry`: a version-2 table decodes to the same `entries : List Entry`, in the order `(side, lo, block)`. The run encoding is a property of the bytes (rule 1 and the rules of section 3.8.1), not of the decoded description; every lemma stated over `tb.entries` (`tableOk`, `pairsOk`, `layoutOf`, `logupOut`) applies unchanged. A refinement proof of the Rust loop `side_sums_runs` against `logupOut` needs only: the run list is a partition of the entry set into stretches of equal `(side, lo, window, cond, cond_pub)`, so that `sum_{e} rho(e) (T + delta_e + W_{w(e)})` and `sum_e rho(e) [cond(e)]` regroup as `sum_{runs} (sum_{i} hi[b_i]) lo[l] (...)` by distributivity; the condition factor is constant on a run.

**A.3 `LANES`.** New constructor

    | lanes (d : ℕ) (ts : List (ℕ × SRef × Gate))

with `SRef` and `Gate` as in `linc` and `dots`:

- `step`: `regs' = regs.set d (∑ t in ts, if gateOpen pub t.2.2 then sref pub t.2.1 * regs t.1 else 0)`, with `sref (.const k) = (k : F)` and `sref (.pub p) = (pub p : F)`;
- `reads = ts.map (·.1)`, `writes = [d]`, `multiOut = false`;
- `outDeg = dmaxL (ts.map fun t => w.deg t.1)` (gates and scalars have degree 0);
- `operandOk`: `1 ≤ ts.length ∧ ts.length ≤ 255 ∧ ts.all (fun t => srefOk d t.2.1 ∧ gateOk d t.2.2) ∧ ∑ t in ts, (P - 1) * smax d t.2.1 ≤ 2^64 - 1`, with `smax d (.const k) = k`, `smax d (.pub p) = if d.isBitPub p then 1 else P - 1`; the bound is a fact about the Rust accumulator only and is not needed for the field semantics;
- S8/S10 walk (`scope'Step`): the default case (clean exactly when every read register is clean);
- S9: `lanes` is not `emitsum`, so `noSum` is unchanged; a `lanes` after the `LOGUP` that writes `act`, `h₁` or `h₂` violates S9 through `writes`.

**A.4 Equivalences used by `Desc::to_v2`.** `lanes d (rs.map fun r => (r, .const 1, .always))` computes `sum d rs`; `lanes d (ts.map fun (r, s) => (r, s, .always))` computes `linc d ts`; replacing a term `(x, s, .always)` by `(a, s, .ifOne p)` when `x` was last written by `sel x p a 0` (or by `(b, s, .ifZero p)` for `sel x p 0 b`) and `x` has no other reader and `a` is not rewritten in between preserves every emitted value. These are the rewrites of `Desc::to_v2`; the payment AIR of version 2 is the version-1 payment AIR under them, with its table re-encoded.
