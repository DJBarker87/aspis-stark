# Integer registration test for one submission

Replace `upper128` in `crates/solmath-stark-air/src/register.rs::config_ok128`.
Keep `derive`, `config_wf` and `ok128::side`, including all three comparisons
`t1−1 ≤ n1`, `q ≤ t1−1` and `0 < n1`. Keep all other registration checks.
A failed derivation, overflow or false comparison returns false and
`register` returns `Error::Security` at this step. Use the same comparison
in `crates/solmath-stark/src/config.rs::config_ok128`. The existing diagnostic
`bits` and `upper_le_pow2` measure the old charge.

The reference sources are at `fc59273c7a5` on aspis-stark-pin.
[FitsInteger.lean](FitsInteger.lean) defines `fits128Int` and proves the
integer identity. [FitsBridge.lean](FitsBridge.lean) proves
`fits128Int_iff_valid` with zero slack on validated descriptions and
`ok128_of_int` without assuming the previous upper bound. The numerical
test alone admits descriptions outside both `WFc` and `side`.
After validation and `WFc`, [QuerySide.lean](QuerySide.lean) proves
that a passing price implies all three query comparisons. Keeping
`side` rejects unsuitable parameters before the expensive calculation.

## Inputs

Use `register::model_params(air)` and the counts at
`air.sec_start[SEC_PROTOCOL] + PROTOCOL_COUNTS`. The corresponding core
fields belong to `Config` and `CircuitCounts`. Widths below are significant
bits after validation and scope checks. The wire uses little-endian integers.

| Symbol | AIR or config_params field | Core source | Wire | Bits |
|---|---|---|---|---:|
| n | air.log_rows | log_rows | u8 | 5 |
| b | log_blowup | log_blowup | u8 | 5 |
| q | queries | queries | u8 | 7 |
| r | air.sumcheck_degree | sumcheck_degree | u8 | 8 |
| cols, base | air.n_cols, air.n_base | cols(), base_cols | sum of three u16, first u16 | 8 each |
| lanes, helpers, links, h | counts at +0,+2,+4,+6 | counts.lanes, helpers, links, link_degree | u16,u16,u16,u8 | 11,3,12,7 |
| openings | air.n_open + air.zk as u32 | claim_sets() | u8 plus flag | 3 |
| k | ood_points | ood_points | u8 | 3 |
| a | ood_max_attempts | ood_max_attempts | u8 | 8 |
| B | query_blocks | query_blocks | u8 | 8 |
| x,y,z | slot_nodes[0..3] | slot_nodes[0..3] | three u16 | 16 each |

Pass the last three rows separately to the new comparison or pass V.
The verifier charges every reserved slot. The draw count only affects
validation. Use `query_blocks` in V.

## Arithmetic and maximum widths

All variables are natural numbers. Subtractions in coefficients saturate
at zero. The exponent differences below are nonnegative. Use checked u128
through the coefficients, widening inputs before arithmetic. The following
expressions use the fields of `ok128.rs::ModelConfig` after `derive`.
Division rounds down unless marked ceil.

| Quantity | Formula | Bits |
|---|---|---:|
| d_o, n0, n1, n2 | 2^n, 2^(n+b), n0/4, n0/16 | 21,29,27,25 |
| d1, d2, d_f, f | d_o/4−1, d_o/16−1, 6, n−4 | 18,16,3,5 |
| X, t0 | 121 d_o n0, least t with 100 t² ≥ X | 55,25 |
| t2, t1, m | ceil(t0/16), 4 t2, t1−1 | 21,23,23 |
| t0², n0 d_o | products | 49,49 |
| l | n0(t0−d_o)/(t0²−n0 d_o) | 53 numerator, 46 denominator, 13 result |
| k0 | ceil(1331 n0²/(3 d_o)) | 67,22,57 |
| k1 | ceil(3993 n1²/(3 d1)) | 64,20,57 |
| k2 | ceil(3993 n2²/(3 d2)) | 60,18,55 |
| s, sq, M | log_n1 = n+b−2, s q, max(512,sq) | 5,11,11 |
| transcript | 9n + 2 cols + k a + 2B + 31 | 12 |
| merkle | x+y+z + 3q + 3(q−1) | 18 |
| V | transcript + merkle | 18 |
| j | V(V−1)/2 + V(V+1) | 36 for either product and the sum |
| claims, inner | openings+k, lanes−1+n+helpers+1+n r+claims | 4,13 |
| s_a | l inner + 2(q−1)+1+2f | 24 |
| copy_deg, copy_term | links (h+4), l copy_deg² | 18,46 |
| df_l, c0_term | 6l, (cols−1) k0 + 2l | 15,65 |
| c1_term, c2_term | k1+df_l, k2+df_l | 57,55 |
| s_b | copy_term+c0_term+c1_term+c2_term | 65 |
| ΔS_a, ΔS_b | (n−1)n(1+r)l + 2(f−1)f, V copy_term | 27,64 |
| S_a, S_b | s_a+ΔS_a, s_b+ΔS_b | 27,66 |
| pairs | l(l−1)/2 | 25 before division, 24 after |

Use the existing 48 little-endian u64 limbs for the remaining operations.
With p = 2³¹−1 and D = 2²⁵⁶ use the existing `ATOM_NUM` for A = ceil(D/p⁵).

| Quantity | Formula | Bits |
|---|---|---:|
| p, D, A, pA, E | p, D, A, pA, D−pA | 31,257,102,133,256 |
| A², A^k, d_o^k, E^k | powers | 203,405,81,1024 |
| m^q, 2^M, W | powers, E^k 2^M | 1417,1665,2688 |
| U_a | S_a A (W >> 256) | 2560 |
| U_b | S_b A² (W >> 512) | 2444 |
| U_o | pairs d_o^k A^k 2^M | 2160 |
| U_q | m^q (W >> sq) | 2441 |
| U | U_a + U_b + U_o + U_q | 2560 |
| factor, first | 2^92+1, factor U | 93,2652 |
| second | j (W >> 164) | 2560 |
| left, right | first + second, W >> 36 | 2652,2652 |

Accept exactly when

    (2^92 + 1) * U + j * (W >> 164) <= W >> 36

For any shift t above, form `E^k << (M−t)` directly. The shifted W has
at most 2688−t bits. Multiply the OOD term by 2^M only once.
Retain the checked shifts and carry tests in `mul`, `add_assign`,
`shl_assign` and `pow_assign`. A limb product plus the output limb and
carry fits in u128. The deliberate modular subtraction of pA in the old
code is exact because 0 < pA < D. Reject a failed checked operation,
including coefficient additions, products, narrowing conversions,
invalid shifts, `sq > 4096` and a nonpositive list denominator.

The widths are upper bounds over the wire format. Run
`python3 fits128_ref.py --widths` to enumerate the 25,088 geometry tuples
with even n from 8 to 20, b from 1 to 28−n, q from 1 to 64 and k from
1 to 4. At each tuple the prices increase weakly with the other counts.
Use r, cols, B and a at 255, slots at 65,535, four openings before the
mask, 1,024 emits, four helpers and h = 64. One LOGUP with two repetitions
uses four helpers. At most four producer sides can each occupy 2^n rows,
and each link uses two of the 4,096 entries, giving min(2048,4·2^n) links.
Independent maxima can overestimate the widths for real programs.
No validated description reaches a u128 or 3072-bit overflow. Keep the
guards for callers outside these ranges.

## Oracle vectors

[fits128-vectors.tsv](fits128-vectors.tsv) has a header and five tab-separated
columns. The case label precedes the SHA-256 of the bytes, the description,
and the old and new full registration Booleans. Descriptions are hex or a
repository fixture path relative to this directory with `!` separating
the tar member. Run `python3 fits128_ref.py --expand all.tsv` to obtain
hex in every row. Running without options checks the saved bytes, hashes
and change in verdict. The numeric function `fits128(data)` expects
validated bytes. A failure of another rule still rejects the description.

| Rows | Count | Old pass | Old reject | New pass | New reject |
|---|---:|---:|---:|---:|---:|
| Shipped | 8 | 8 | 0 | 8 | 0 |
| Small and Maximum | 2 | 2 | 0 | 0 | 2 |
| register_diff | 14630 | 5536 | 9094 | 5536 | 9094 |
| Boundaries | 100 | 66 | 34 | 26 | 74 |
| Total | 14740 | 5612 | 9128 | 5570 | 9170 |

The corpus follows `tests/register_diff.rs` at `0c128aedf2b` on
aspis-stark-pin2 in order, including duplicates. It reads the 6,144
agreement rows, 451 active rows, 33 S12 rows and both payments, then
applies 4,000 mutations to each payment using one xorshift64 stream.
No corpus row changes verdict. To regenerate, pass `--native` and the
release binary of the unmodified `solmath-stark-air` example
`lean_agreement` at `fc59273c7a5` with feature `std`. The first pass
reads the CLI's per-index differences from an all-false input. The second
checks all 14,725 distinct strings with those verdicts and exited 0 with
zero disagreements. The proved implication permits filtering the old
passes to obtain the new verdicts.

The 24 adjacent degree pairs use the Small geometry and vary k, attempts
and the final capacity. Degree 52 passes and 53 fails in each pair.
The other 52 rows exercise wire extrema, out-of-range inputs and wide
products. Since the machine overflow branches are unreachable on the wire,
`guard_tests` separately tests the last fitting and first overflowing
operands for addition, multiplication, shifts and squaring at both widths.

Run `python3 fits128_ref.py --lean fits-input.txt` and compile
[FitsVectors.lean](FitsVectors.lean) with the generated file in the
working directory. Lean compared V, U, W, j and the raw decision on 360
projections, including all 100 boundaries, ten fixtures and 250 corpus
rows. The compiled evaluation matched throughout (exit 0, 1.35 s,
3,064,336 KiB peak RSS, zero swaps). The projection test includes
invalid inputs before rejection and checks arithmetic independently of
parsing. The input SHA-256 was
`1a80c9f4c572fa679ee9617ea39320b82f44ce2ce1b3a0f30a6e572cab681aea`.
