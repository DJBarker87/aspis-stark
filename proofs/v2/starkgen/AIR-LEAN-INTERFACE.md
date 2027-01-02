# AIR description and the Lean `Air cfg` interface

This file maps what a registered AIR description (`crates/solmath-stark-air/AIR-FORMAT.md`, version 1 as of solmath-stark-air `ca050347091`, which adds the four soundness counts to Protocol) and the verifier configuration (`crates/solmath-stark/INTERFACE.md`, version 3, in the solmath-stark-core worktree) determine onto the Lean model of [StarkGen/AirModel.lean](StarkGen/AirModel.lean). It lists the static rules a description must satisfy for the soundness theorem of the model to apply to it. Each rule is a predicate on the decoded description, computable from its bytes; together with `validate` (format section 5) and `config_ok128` they form the registration validity check.

## 1. Configuration fields

`StarkGen.Config` is built from the Shape and Protocol sections and from counts of the Program and LogUpTables sections. The verifier-side fields follow the table "Lean model correspondence" of `INTERFACE.md`; the circuit-side fields are counted here.

| `Config` field | Source in the description | Rule |
|---|---|---|
| `n` | Shape `log_rows` | format: even, `8 ≤ n ≤ 20` (so `4 ≤ n`, `Config.WF.shape`) |
| `cols` | `n_base + n_c2 + n_c1` | format: `≤ 255` |
| `base` | `n_base` | S1 below |
| `dR` | Protocol `sumcheck_degree` | format rule 11: at least the static degree bound of section 6 |
| `openings` | `n_open + zk` | S1: `zk = 1`, so `openings = n_open + 1 ≤ 5` |
| `k` | Protocol `ood_points` | format: `1 ≤ k ≤ 4` |
| `q` | Protocol `queries` | format: `1 ≤ q ≤ 64` |
| `dO, N₀, N₁, N₂, d₁, d₂, dF, f` | `2^n`, `2^(n+log_blowup)`, `N₀/4`, `N₁/4`, `2^n/4 − 1`, `2^n/16 − 1`, 6, `n − 4` | fixed by the two four-to-one folds (`fold_log_arity = [2, 2]`) |
| `lanes` | Protocol `lanes` (offset 34) = number of `EMIT` instructions | format rule 13 |
| `helpers` | Protocol `helpers` (offset 36) = twice the number of LogUp helper columns (`h` and `(1 − act)·h` per column) | format rule 13 |
| `links` | Protocol `links` (offset 38) = producer entries over all tables | format rule 13; S4 |
| `dLink` | Protocol `link_degree` (offset 40) = largest `n_lanes` of a table | format rule 13; S4 |
| `L, T₀, T₁, T₂, K₀, K₁, K₂` | derived from `n`, `log_blowup` (section 4) | `config_ok128` |
| `a, b, c` | field atoms of `F`, `G` and `F` outside the excluded OOD set | `Config.withM31` |

Program has no branches or loops, so each instruction runs exactly once per evaluation and `lanes` is a count of opcodes. A fingerprint `tag + Σ_{i<len_w} λ^{i+1} z_i` has degree `len_w ≤ n_lanes` in `λ`, so `link_degree` bounds the degree of every link polynomial; every charge is monotone in `links` and `dLink`, so an overcount is sound.

## 2. `Air cfg` fields

`Air cfg I₂ E K` (with `E = F` the quintic field, `K = G` the degree-10 extension, `I₂` the second fold line of `N₂` points) has the following fields. A description `desc` and a public-input buffer `pub` determine one `Air cfg`; `evaluate` is the interpreter of format section 2.

| Field | Type | Meaning for a description |
|---|---|---|
| `terminal` | `Challenges E → E → (Fin n → E) → E → E → (Fin n → E) → (Fin openings → Col → E) → E` | `evaluate(pub, claims, α, ch)` where `α` is the masked-round point, `claims` the column evaluations at the `n_open` opening points and the mask claim set, and `ch` the challenge vector laid out from the roles (copy pairs, θ, equality point ζ, μ, η) by rule S3 |
| `rows` | `Challenges E → Trace E → Row → Fin lanes → E` | `rows z t r i` is `C_i` of the program evaluated with every `LDCOL c o` replaced by the value of column `c` at row `π_o(r)` of the trace `t` (the Boolean-point value of the opening), selectors at row `r`, and the copy challenges `z` |
| `sums` | `Trace E → Fin helpers → E` | `sums t j` is the value of the `j`-th `EMITSUM` term on the Boolean hypercube sum of the trace, the total that a valid trace makes zero (question A5) |
| `maskTotal` | `Trace E → E` | sum of the mask column over the `2^n` rows (the mask-sum row of the transcript) |
| `link` | `BaseTrace E → Fin links → E[X]` | for the `i`-th producer entry, the difference of its fingerprint and its matched consumer fingerprint as polynomials in `λ`, zero when the entry's condition is false (rule S4) |
| `weight` | `(Fin n → E) → (Fin k → E) → Fin claims → Row → K` | the multilinear weight of row `r` in claim slot `j`: `eq(π_o(α), r)` for the `openings` semantic slots (`o` the opening of the slot, the mask slot at `α`), and the circle-code evaluation weights at the `k` out-of-domain points |
| `inactive` | `Row → K` | the inactive-claim weight of the verifier core (`ZkWeights` batching kind 0) |
| `finalEval`, `queryWeight` | `(Tail → K) → (Fin f → K) → K`, `I₂ → Tail → K` | the final-message evaluation and the query weights of the final sumcheck, fixed by the geometry (`n`, `log_blowup`), not by the program |

`link` depends on the base columns only, `rows` and `sums` on the whole trace; `weight`, `inactive`, `finalEval` and `queryWeight` depend on the opening kinds and the geometry, never on the constraint program. The identities that connect `terminal` with `rows` and `sums` (the semantic partial sums), `link` with the LogUp lanes, and the weights with the openings are the premises `Identities` of the V2 model, which the parametric model retains with the same statements.

## 3. Static rules for registration

A description is in the scope of the theorem when `validate` accepts it and all of the following hold. Each rule reads only the decoded sections.

- **S1 (shape).** `zk = 1`; `n_c1 = 1`; `mask_col = n_base + n_c2` (the last column). Then `cols = base + helperCols + 1` with `helperCols = n_c2 ≥ 1`, which is `Config.WF.shape` (`base + 2 ≤ cols`). The model's word layout is base columns, helper columns, mask column, in that order.
- **S2 (outputs).** `lanes ≥ 1` (format rule 10) and `helpers ≥ 0`; both are counts of opcodes, at most 1024 and 64.
- **S3 (challenge roles).** `pre_c2 = 4` and the four pre-C2 challenges are the two copy pairs `(λ₁, χ₁, λ₂, χ₂)` in that order; `post_c2 + zk = n + 3`, of which `n` consecutive rows starting at `zc` are the equality point ζ, one is `theta_index`, and the remaining two are μ and η in transcript order (question A1). So `n_ch = n + 7`, as in V2 (`n = 10`, 17 challenges).
- **S4 (copy argument).** At most one LogUp table is used (`n_tables ≤ 1`), by exactly one `LOGUP` instruction with `k = 2` (two repetitions, which the model charges as `L·(copyDeg·a)²`). Entries pair up: every `tag_delta` occurs on exactly one producer entry (`side < n_p`) and exactly one consumer entry, so that the two fingerprints of a pair have the same constant coefficient `tag_base + tag_delta`, and distinct pairs have distinct `tag_delta` (the model's `Links.shared` and `Links.tags`). `links` counts the pairs, enabled or not. The window registers `z[..]` are loaded only by `LDCOL`/`LDCOLS` of base columns (`col < n_base`) at the identity opening, so that `link` depends on the base trace alone. The two `LOGUP` outputs `d[0]`, `d[1]` are each `EMIT`ted, and each helper register `h_j` is an `LDCOL` of a helper column at the identity opening. The number of sides (`n_p, n_c ≤ 4`) is not restricted: the V2 payment uses two producer and two consumer slots per row. A description with no LogUp table has `links = 0`.
- **S5 (conditions).** An entry with `cond ≠ 0` is enabled or disabled by its public bit; the pairing rule S4 applies to the entries enabled by the public input, and a pair's two entries have the same condition, so that enabling is by pairs.
- **S6 (degrees).** The model's sumcheck charge uses `dR = sumcheck_degree`; the copy charge uses `dLink` and `links` as above; the final rounds have degree two and the fold messages degree `dF = 6`, both fixed by the verifier core.
- **S7 (field).** `links < 2^31 − 1`, so the multiplicities `1 ≤ m ≤ links` of the LogUp residues are nonzero in `F` (the model's `CopyTests.char`); with `n_entries ≤ 4096` this always holds.

A description that violates S1 to S5 may still be a valid AIR for the interpreter; the theorem says nothing about it, and registration in the proved scope rejects it.

### Solana registration bound (stricter in Rust)

In addition to `validate`, S1 to S12, and `config_ok128`, Rust registration (`solmath_stark_air::register`) rejects any description whose public-input buffer length `4·(n_base + n_bit) + 20·n_ext` exceeds `MAX_PUBLIC_INPUT_BYTES = 10,239` bytes (`Error::PublicTypes`, on-chain custom code `0x108`). The bound is derived from Solana's `MAX_CPI_INSTRUCTION_DATA_LEN = 10,240` bytes minus the 1-byte `TAG_VERIFY` opcode prefix (with 4-byte M31 granularity, the largest registerable buffer is `10,236` bytes). Because every description accepted by Rust `register` still satisfies the Lean predicate (Rust is strictly narrower on the `[10,240 .. 81,920]`-byte public-input range where `n_pub ≤ 4096`), every soundness theorem proved for the Lean predicate applies unchanged to every Rust-registered description. Seven boundary and divergence vectors (`10,236` B accepted by both; `10,240` B, `10,412` B, and `81,920` B accepted by the Lean predicate and rejected by Rust with `Error::PublicTypes`) are checked in `crates/solmath-stark-air/tests/vectors/b3_public_input_delta.tsv` and `crates/solmath-stark-air/tests/register.rs::b3_public_input_buffer_limit_stricter_than_lean`.

## 4. Derived analysis parameters

`config_ok128` computes, from `n` and `log_blowup`: `T₀` the least `T` with `121·dO·N₀ ≤ 100·T²`; `T₂ = ⌈T₀/16⌉`; `T₁ = 4·T₂`; `Kᵢ = ⌈1331·Dᵢ·Nᵢ²/(3·dᵢ)⌉` with `D₀ = 1`, `D₁ = D₂ = 3`, `d₀ = dO`; `L = ⌊N₀(T₀ − dO)/(T₀² − N₀·dO)⌋`. At V2 (`n = 10`, `log_blowup = 13`) this gives `T₀, T₁, T₂, L = 101951, 25488, 6372, 469`, the V2 values; the caps are the least values satisfying `Config.WF`, smaller than V2's `k0, k1, k2`.

## 5. Questions for solmath-stark-air

The model takes the reading stated after each question.

- **A1.** Which challenge rows hold μ and η, and is the C2-root row θ? *Reading:* θ is the C2-root row (`theta_index = pre_c2`), ζ follows it, then μ, then the mask-row challenge η (the ZK challenge), as in the payment evaluator's permutation of V2's `wide` array.
- **A2.** Are several LogUp tables or several `LOGUP` instructions intended for registered AIRs? *Reading:* not in the proved scope (S4); a second copy argument needs a second copy stage in the transcript and its own charge.
- **A7 (answer to the question in format section 3.3).** The model's `links` is the size of the index set of `Links`: every matched pair has an index whether or not its condition enables it, and the charge `L·((links·dLink + 4·links)·a)²` bounds the degrees of the products over all indices, so register the number of pairs including gated ones. For the payment AIR that is 139: `COPY_LINKS_24` equals the split-key schedule `edgesNK` (`nkmodel/Base.lean`, 139 links) entry for entry. The V2 model's `Link = Fin 133` (`lean436/P6/Parameters.lean`) is the earlier payment layout (three edges through row 1018, no Option B3 edges, no `ak` link), so `Air v2` reproduces that model, not the current copy graph. The current verifier's copy stage is bounded in `nkmodel` by `469·(3346·a)²` using the enabled-count bound (at most 118 links enabled), which is below the 133-link charge `469·(3724·a)²`. Registering with `links = 139` gives `469·(3892·a)² ≈ 2^-277.27`. Details are under "Copy-link count" in STARKGEN.md.
- **A3.** Can producer and consumer entries of one pair use windows of different lengths? *Reading:* yes; `dLink` is the maximum over both.
- **A4.** Is `zk = 0` intended for registered AIRs? *Reading:* not in the proved scope (S1); the model's transcript has the mask-sum row.
- **A5.** Is every `EMITSUM` term a helper total that an honest trace makes zero (the LogUp balance), or may a sum term carry a nonzero public value? *Reading:* the former; the model's `ValidRows` requires every helper sum to vanish.
- **A6.** May the copy windows read extension columns? *Reading:* no (S4), because the model's copy links are functions of the base trace.
