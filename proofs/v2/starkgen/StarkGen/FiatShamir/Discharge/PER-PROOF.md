# One submission and no other reads

[FITS128-SPEC.md](FITS128-SPEC.md) gives the registration rule.
[Headline.lean](Headline.lean) proves the one-submission and work
bounds for `Registered128`. The calculations below compare that rule
with the earlier `Registered` predicate.

Fix `Q = 0`, `k = 1` and `V = verifierCalls d`. The bound for this budget
is `genFactor d · genSubmission d + J(V)`. A value above 2⁻¹²⁸ means that
this upper bound cannot certify the per-proof claim. It gives no lower
bound on a prover's probability of success.

## Decoded descriptions

There is no largest value over `Registered d ∧ Scope d`.
[SlotCounts.lean](SlotCounts.lean) proves `unbounded_single`. For every
natural m, take Fibonacci (10,13,21) with the third Merkle capacity
m·2²⁵⁶ + 1. The model requires a positive capacity, with no upper limit.
The count V is at least m·2²⁵⁶, so J(V) alone is at least m.
Changing just the threshold in `Config.Ok128` leaves the slot counts
outside the check.

[Margin.lean](Margin.lean) proves `single_of_fits128` for the full decoded
range. Retain the existing query majorant, let ℓ be the Johnson list bound
and let f = n − 4. The only repeated charges are the equality, masked,
final-round and copy rows. Add the following to the coefficients of
`upper_le_pow2_checked` in `crates/solmath-stark/src/ok128.rs`.

    ΔS_a = (n−1)n(1+dR)ℓ + 2(f−1)f
    ΔS_b = V · copy_term

Write W = E^k · 2^M for the existing common denominator, with k here the
number of OOD points. Let U be the resulting integer numerator and let
j = V(V−1)/2 + V(V+1). The exact integer test for `fits128` is

    (2^92 + 1) U + j (W >> 164) ≤ W >> 36.

Both shifts are exact since M ≥ 512. This uses the uniform factor bound
from `registered_factor` and the existing power bound on sampling without
replacement. With these two majorants the test uses the full available
budget. An implementation must reject on checked arithmetic overflow.

## Fixed-width Rust descriptions

The earlier experiment replaced exponent 128 by 129 in
`register.rs::upper128`. Its finite calculation uses Rust wire widths.
The registration rule uses the exact integer comparison above.

The native harness called `solmath_stark_air::register`, `Config::validate`,
`ceiling::air_verify_ceiling` and the existing `upper_le_pow2` at 129 on
the bytes at revision `4cb17ac2eaf`. All ten passed registration and
configuration validation. The eight shipped descriptions passed at 129.
Both additional fixtures failed at 129. The values in the last three
columns are multiples of 2⁻¹²⁸ rounded for display.

| Description | V | Estimated VERIFY ceiling (CU) | upper | genError | Test with added charges |
|---|---:|---:|---:|---:|---:|
| Fibonacci | 1623 | 610859 | 0.020921 | 0.024844 | 0.025010 |
| Chain | 1736 | 974815 | 0.001550 | 0.014037 | 0.014037 |
| Payment v1 | 1369 | 1224010 | 0.021564 | 0.030205 | 0.030370 |
| Payment v2 | 1369 | 1183937 | 0.021564 | 0.030205 | 0.030370 |
| Preimage | 1312 | 1045087 | 0.192860 | 0.204895 | 0.205792 |
| Range check | 1330 | 1154289 | 0.192875 | 0.204909 | 0.205807 |
| Claim | 1316 | 1139822 | 0.192900 | 0.204934 | 0.205832 |
| Allowlist | 1312 | 1070128 | 0.192870 | 0.204904 | 0.205802 |
| [Small](fixtures/small) | 1248 | 841616 | 0.945442 | 1.516805 | 1.517738 |
| [Maximum](fixtures/maximum) | 198823 | 43883545 | 0.986440 | 1.557804 | 1.558736 |

The program also applies a 1,390,000 CU ceiling in
`programs/solmath-stark-verifier/src/lib.rs`. The small example passes this
check. It uses Fibonacci with n = 8, b = 20, q = 13, degree 255, two OOD
points and 338 nodes per slot. The seven extra masked rounds contribute
7·8·255·5358·atom. There are no copy links. Pricing the query row once
and charging the repeated rows individually explains the excess.

### Maximum at the AIR registration interface

The last row maximises the expression over the fixed-width Rust
`register` predicate before the program applies its VERIFY ceiling.
The circuit has n = 8, b = 20, q = 13, degree 255, four OOD points,
four openings before the mask, 252 base columns, two C2 columns, one
C1 column, 1,024 emits, four helpers and 1,024 copy links of degree 64.
The three capacities are 65,535 each. Both retry and block limits are
255. Let p = 2³¹ − 1, D = 2²⁵⁶, A = ⌈D/p⁵⌉, a = A/D and c = A/(D−pA).
The exact rational value in factored form is

    (a p⁵)^508 · (93341775 a + 37005139240050906861 a²
        + 14351403 (256 c)^4 + choose(72091,13)/choose(67108864,13))
        + 59295977405/D
    ≈ 2^(-127.36048668975123).

[registration.py](registration.py) enumerates 25,088 tuples (n,b,q,k),
where n is even from 8 to 20, 1 ≤ b ≤ 28−n, 1 ≤ q ≤ 64 and 1 ≤ k ≤ 4.
For each tuple the OOD and registration query charges are fixed. Their
sum alone can rule out the tuple. For the others, all remaining prices,
the factor and V are nondecreasing in the counts. S4 permits at most
one LOGUP with two repetitions. Each producer side has at most one entry
per row, by the strict order or run uniqueness check. At most four sides
produce, and each link requires two entries among at most 4,096. Thus
the link count is at most min(2048, 4·2ⁿ). The program limits the emit
count to 1,024. The other maxima come from `format.rs` and the u8 and u16
fields in `builder.rs`.

At exponent 128 the last row attains every count maximum in its tuple.
Every other tuple gives at most 1.557764 units, using even the uniform
factor bound. At 129 every surviving tuple gives less than 0.696377
units. This argument allows tuples with incompatible counts when taking
upper bounds. The attained maximum uses a single registered byte string.

### Reproduction

Run `python3 registration.py` in this directory. The first ten rows of
[registration.out](registration.out) give the name, SHA-256, V and the
three scaled values above. The comparisons use rational arithmetic.
The two payment files are in `Bytecode/vectors`. Fibonacci and chain are
the pinned `fib_n10_b13_q21` and `chain-n10-b14` AIR files. For each of
the four templates the input is `compiled.description` from calling the
corresponding `solmath_stark_gadgets::templates` function with
`Default::default()`.

[Native output](registration-native.out) gives the register result,
estimated CU ceiling and exponent-129 Boolean on consecutive lines for
each input. The driver source SHA-256 was
`9ba7997446cffddda4385786cb19e07847bd3c1aaa3a11c956d52e96a83b62b7`.
The native driver linked the unmodified crates in release mode, with a
single build run. The initial manifest omitted the explain example
(exit 101, 0.01 s, 20,584 KiB). Including the pinned examples and tests
gave exit 0, 22.21 s, 256,508 KiB. Adding the small fixture and ceiling
checks took 0.30 s and 132,812 KiB. The final driver with the 129
comparison took 0.32 s and 133,676 KiB. Both exited 0 with cached crates.
All runs used the same capped scope settings as the Lean checks and
recorded zero swaps.

### Lean checks

[runs-single.tsv](runs-single.tsv) lists the source path, exit status,
elapsed seconds, peak RSS in KiB, swaps and SHA-256 of each final target.
[axioms-single.tsv](axioms-single.tsv) records the declarations checked.
The first arithmetic passes included a failed elaboration of the uniform
factor and two failed passes on the Fibonacci estimate. The final proofs
bound the two density terms separately and group the 21 query factors
into seven triples. The byte results are `Rust.fibonacci_bound` and
`Rust.payment_bound`, both strictly below 2⁻¹³³ under their stated
single-submission budgets.
