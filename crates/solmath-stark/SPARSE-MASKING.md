# Masking a registered circuit with a public set of active rows

Write N = 2^n, number rows from zero and put the most significant row bit
first. For A active rows the verifier multiplies the whole combined expression,
including the helper sums, by the multilinear extension B(A,x) of [row < A].
For A < N start with v = 0 and visit the bits of A from low to high. At bit
i use z = x[n−1−i]. If the bit is zero replace v by (1−z)v, otherwise by
1−z(1−v). The two branches interpolate the two possible values of the
next Boolean bit. Induction on the suffix gives the indicator on the cube,
using at most n field products. B(N,x) = 1. At A = N/2 the result is
exactly 1−x[0].

Use version 2 with FLAG_PREFIX and bit 3 (FLAG_INTERVAL), and append A as
a little-endian u32 after tau in Shape. Require 0 < A < N. With no extra
flag the endpoint remains N/2. A separate flag keeps the old Shape length,
proof layout, registered bytes and AIR identifiers intact. The verifier
binds every endpoint through the hash of the entire description.

## Degree and registration

For 0 < A < N put t = v₂(A). The degree of B in coordinate j is
g_j = [j < n−t]. Low bits below t never affect the comparison. For each
higher bit the comparison changes on some Boolean edge across the cut,
so the degree is exactly one. If c_j and s_j are the validator bounds for
the combined constraint before the equality factor and for the sum terms,
the resulting vector is d_j = max(c_j+1,s_j)+g_j. The common declared
degree d must dominate every d_j. The additive masks have degree at most d
in each variable. Registration retains the uniform n d charge even when
some d_j are smaller.

In the notation of `solmath-stark/src/ok128.rs`, take a = ceil(2^256/m^5)/2^256,
m = 2^31−1, c = a/(1−ma), L = the list bound and p = o+1+k for o ordinary
points and k OOD points. Apply the same well-formedness and query conditions
and require

    S_a a + S_b a² + binom(L,2)(dO c)^k + ((T1−1)/N1)^q ≤ 2^−128
    S_a = L(lanes−1+n+helpers+1+n d+p)+2(q−1)+1+2f
    S_b = L(links(dLink+4))²+(cols−1)K0+2L+K1+K2+2dF L.

The counts include U,V,D and the mask opening. The numeric test concerns
the model bound. The verifier never relies on a prover rank test for
soundness.

All copy endpoints, including entries inside compressed tables, must lie
in the active set. Require every xor offset below 2^t. This condition
preserves each complete block of 2^t rows. Keep row A as witness data
when Next can read the successor of row A−1. For compatibility the half
layout always reserves the successor. Other inactive rows supply padding.
The gate excludes the whole inactive set from helper sums, so the boundary
functional stays zero.

Each base column opens at o ordinary points, one additive mask functional
and k OOD points. Each quintic output gives five M31 coordinates. Each
query contributes four base coordinates after the invertible fibre
transform. Thus r = 5p+4q independent base draws are necessary for full
row rank. With e reserved successors require N−A−e ≥ r. A helper has
p+4q quintic observations and can use the same positions. A base rank
of r implies full helper rank by expansion of any quintic dependence.
The n(d+1) selected D entries supply the mask polynomials. Outside these
entries the mask functional vanishes, leaving p−1+4q quintic observations,
so require N−n(d+1) ≥ p−1+4q.

Query channel u uses exactly the coefficients j ≡ u mod 4, or rows with
digit tau[0] equal to u. Put w = 4^tau[0]. Below b there are
floor(b/(4w))w + min(w,max(0,b mod (4w)−uw)) rows in channel u.
Subtract the count below A+e from N/4 and require at least q in every
channel. For the half layout the high digit leaves two channels empty,
and every other digit gives at least floor((N/2−1)/4) rows per channel.
This recovers the original tau rule under the capacity check. On spare D
the contiguous coefficient prefix already supplies q per channel. Counts
are necessary. The prover still checks the two actual ranks and that the
U,V multipliers form a basis, making one attempt.

## Several active runs

Bit 4 (FLAG_ACTIVE_RUNS) with FLAG_PREFIX replaces bit 3. The Shape
suffix consists of one to eight pairs of little-endian u32 endpoints
[l,h), ordered with 0 ≤ l < h < N and a strict gap between consecutive
runs. The suffix length determines the count. A single run starting at
zero uses the interval encoding. An inactive row at the end avoids
wraparound. This implementation declares the same free rows for each
ordinary column. With Next the prover keeps h for each run. Subtract
the occupied channel counts for [l,h+e) from N/4 and use the same rank
requirements as above. Require alignment for every endpoint and active
membership for every copy endpoint. The verifier sums B(h,x)−B(l,x)
over the runs. The least trailing-zero count among nonzero endpoints
gives a safe degree vector by the interval formula. The estimated extra
charge above the 500 CU gate is 500+400n CU per nonzero endpoint,
allowing one product, two subtractions and indexing per bit. The legacy
half path still uses a single subtraction and product.

## Exhaustive algebraic check

The build host command `python3 -B crates/solmath-stark-prover/tests/test_fixed_tape.py -v`
passed both tests. The original four-cell histograms still agree for
3^14 draws per witness and disagree for all four negative controls in
ZK-DESIGN. The new eight-cell example uses the actual gate for [0,3)
and then for [0,2) ∪ [3,4). The two witnesses start with (0,0) or
(1,2) and the third active entry is zero. Each satisfies the same sum
constraint over F₃. The other five entries are random. Multiply the trace
MLE by the indicator MLE, so the degree is at most two per variable.
Use D[0] for the combined constant, D[1] as spare and the remaining six
cells for the linear and quadratic coefficients of the three masks.
The toy uses no successor, OOD, copy or query messages.

The histogram key includes the mask sum, the three transmitted pairs of
round coefficients, the ordinary and mask observations of all four columns,
and both components of the six transmitted fold coefficients and two final
entries of Q = A + D + (1+i)U + (1−i)V. There are 3^29 draws per witness.
To count the full histograms without materialising them, count equal-output
pairs. Each field message is linear in the columns at fixed challenges.
Each difference of random draws occurs exactly M times among M² ordered
pairs, for M draws. Enumerate the differences on each column, retaining
zero differences on direct observations. Match opposite round and fold
differences. Equality of the imaginary folds requires equal U and V folds,
so square each fold multiplicity and double the contribution to the real
fold. If W and C count matching differences within one witness and across
witnesses, the squared distance of histogram counts is 2M(W−C). The two
within-witness counts agree by translation.

Both layouts gave these exact counts. The ordinary and mask image on
padding has size 9 on the first tape and 3 on the second. The spare
ordinary image has size 3 on both.

| Tape | Omitted randomness | M | W | C |
|---|---|---:|---:|---:|
| (2,2,2) | none | 3^29 | 27 | 27 |
| (2,2,2) | padding | 3^24 | 1 | 0 |
| (2,2,2) | U or V separately | 3^21 | 1 | 0 |
| (0,0,1) | none, before rejection | 3^29 | 81 | 0 |

## Declared cells and the payment layout

A circuit can use a column at different rows from its copy helper. Keep
the support of each equation, the rows of the copy relation and the sets
of free cells separate. In particular, applying the copy selector to all
the payment equations would remove Poseidon2 constraints.

For the general format I would extend Shape with a length-prefixed list of
public sets and use u16 indices into the list. A set has a tag, a u16 count
and either disjoint ordered u32 run pairs or a bitmap of N bits in row order.
Run sets may gate entire equations. A single contiguous run costs at most
two endpoint evaluations, or an estimated 1,000+800n CU before the final
product. Existing SELPROD and SELSUM also express disjoint subcubes by
products of fixed-bit literals and sums over distinct assignments. For a
bitmap used only for padding, the prover needs membership and the verifier
needs no polynomial evaluation. Reference a set per ordinary column,
a set for copy activity, and, for each balanced column, one u32 dependent
row. Encode the D coefficient indices in (round,power) order, either
explicitly or as equal-length segments with u32 starts. Require exactly
n(d+1) distinct in-range indices, excluding the dependent row after tau.
Hash the section with the rest of the AIR.

For each Boolean row, substitute the row bits, successor and xor addresses,
and all selector and table memberships. Interpret registers as polynomials
in named cell variables, public inputs and challenges. Constant-fold zero
factors before taking the union of dependencies. Keep dependencies through
both branches of public conditions, every operand of a macro, table windows,
helper construction and the sum terms. A conservative checker can reject
any declaration that intersects these dependencies. To admit cancellations
one can normalise the affected residuals with indeterminates for the free
cells and check that all coefficients of positive free degree vanish,
including after substituting the balancing equations. A single evaluation
on the supplied witness cannot certify independence for all draws. The
compiler can merge the complement of the used rows into runs and take
the complement of the per-column read sets to find additional free cells.
Re-evaluate the completed trace before publication. The independent check
of semantic freedom belongs with witness generation. The on-chain verifier
must enforce the public gate, helper scope, verified opening weights and
degree regardless of the prover's choice of noise.

For a gated sum over active rows a helper only needs its active values.
For the payment convention let I be the copy-inactive set. Compute each
active helper from its endpoint fractions, draw the independent free
entries and set the dependent entry u in I to minus the sum over I except
u. Do this separately for every column including D, using a spare position
for D. Then every inactive sum and the G-batched boundary are zero. The
sum over all rows of each helper equals its active sum. Keep both the
total and inactive helper terms in the terminal. On coefficient vectors
the balanced noise directions are e_j−[row(j)∈I]e_u, with u here in
coefficient order. The boundary weights are the pullback of [row∈I].
When the mask selects a position in I its effect on u must also enter
the direct and fold observations.

### Two different rank tests

With two reserved full columns and zero boundary, apply the matrix T of
ZK-DESIGN to the declared free positions of each ordinary column. Check r
over M31 for base columns, s=p+4q over F for helpers and s−1 over F after
deleting the mask row on spare D. Identical supports need only one check.
For a balanced subspace apply T to the directions above. The full-batch
simulation needs U and V to span the whole batch space used by the model.
If all columns have zero boundary, use the kernel of the boundary in
place of the full vector space for X and Q, and require the two multipliers
to induce an additive equivalence there.

More precisely, fix a passing external tape and satisfying witnesses with
the same public statement. Assume independent uniform draws, total helper
construction, zero Boolean constraint sum for every draw and sufficient
interpolation degree. The ordinary observations must be an additive
surjection plus a fixed offset, after any bijective triangular translation
of helper padding conditional on the base. The D non-mask observations
must be a surjection on the independent spare coordinates plus the selected
contribution. The initial sum and positive coefficients must equal roundMap
plus a padding-dependent offset with zero initial component and nonzero
scales. The terminal mask must equal the final running claim minus the
publicly evaluable constraint contribution. The projection of the other
columns' batch must be the aggregate of their observations, including the
mask claim. All remaining field messages must be a common deterministic
function of this joint view. These are the hypotheses for applying
`StarkGen.Zk.fixedTape`. The seeded transcript additionally needs the
joint oracle, hash, salt, sampling, timing and abort analysis described in
ZK-DESIGN. Independent tapes do not condition a Fiat–Shamir transcript.

The payment uses its two helpers in place of U,V. Its rank guard projects
only to the disclosed batch messages. For h helpers and one D build an
F matrix with (h+1)N columns. Put each column's direct and boundary
observations on its own block, then append real and imaginary rows for
each disclosed G functional. For two four-way folds the row count is

    (h+1)(p+4q+1) + 2(N/16 + 4q + 14).

The last 14 include both implied coefficients. Use the actual column
multipliers, fold challenges and relation weights. Order columns by spare
D, selected D, inactive helpers and active helpers. In the two-helper
case require a rank increase of one on adding selected D, zero on adding
active helpers, and independent helper multipliers. Check separately
that the extra dimension is the terminal mask functional and that the
round map has full rank. For a more general grouping require containment
of every witness-dependent variation in the free image conditional on the
round and boundary values. Mere row counts cannot certify this condition.

At N=1024, h=2, p=7 and q=21 the joint matrix has 600 rows and 3,072
columns. The groups have sizes 744, 280, 1,618 and 430. The base test
in `f5w24_rank.rs::trace_guard_w24` compares each balanced free image
against all balanced directions, with 119 rows. It also accepts equality
of two deficient ranks. The payment is an instance of the declared-set
and projected-observation design. Applying the full-batch theorem directly
would require two independently uniform hiding vectors, which the two
constrained helpers do not supply.

### Payment cost estimate

I counted the actual version-2 payment description with
`aspis-stark-air-payment-tests/tests/sparse_layout.rs::payment_counts` (source repository; not included here).
The copy selector covers 215 rows in 138 runs. In coefficient order there
are 12 distinct inactive masks on blocks of 16. The free sets of the 27
base columns have 221 to 796 entries including the balancing row 1023.
Each helper has 809 inactive positions. The 280 selected D coefficients
are the first 14 positions of blocks 4 through 19 and 60 through 63,
all copy-inactive. A spare inactive position balances D. The n=10,
b=13 payment has three ordinary openings, three OOD points, d=27,
21 queries, 42 base lanes, 30 columns and 1,001 sibling slots.

There is also an endpoint obstruction for this ordering. The payment
uses block 63, including row 1010. The xor opening with mask 12 requires
16-row alignment, so a global active run containing that row would end
at 1024. The layout requires an inactive final row.

The implemented run mode cannot register that masked payment. It has
one global gate, at most eight runs, a contiguous mask and two reserved
hiding columns. For a future mode using the payment's own projected
guard I estimate that one VERIFY could fit if the verifier groups the
coefficient weights as in `PaymentZk::accumulate`. Keep the payment's
existing bytecode and sum terms. The fitted estimate for the unflagged
version-2 description is 1,183,937 CU by `ceiling::verify_ceiling` with
359,938 interpreter CU, 8,967 description bytes, 1,216 public bytes and
65,372 proof bytes. The existing proof slots suffice. Reserve 4,096 extra
description bytes for 27 bitmaps of 128 bytes, indices, dependent rows,
64 group labels, twelve u16 masks and twenty segment starts, reusing the
copy set for both helpers. Charge 1,024 more CU for the description.

For each of the 64 blocks add its equality weight to the corresponding
group. For each of 16 slots sum the contributing groups, at most 12.
Allow 150 CU per iteration including the F addition, or 38,400 CU.
Pair the two 14-entry segments in each round. For x the round challenge,
multiply the first equality weight plus x^14 times the second by the mask
multiplier. The first fourteen powers then contribute to the same fourteen
slots. Allow 20 products or squares and 15 additions per round as in
`PaymentZk`, at 250 and 100 CU respectively including indexing. This
adds 65,000 CU. With 5,000 CU for setup the estimated ceiling is
1,293,361 CU, below the 1,390,000 registration limit. The allowances are
estimates based on the arithmetic profile in the scope note. The grouping
would need validation against tau and the declared sets at registration.
A flat loop over 280 coefficients at 600 CU each plus 2,000 setup and
the group charge would cost an estimated 1,393,361 CU including the
description and original verifier. The estimate depends on grouping.
It covers verification alone. Fitting registration and a real caller
with settlement requires measuring both on the corresponding ELF.

## Compiler and prover behaviour

`Circuit::masked(true)` selects the interval automatically. Use
`active_rows(r)` for exactly r logical rows. Previously this constructor
rounded up to an odd power of two. `rows(r)` still rounds up to a supported
power of four. `trace_rows()` gives a lower bound and the compiled report
gives the actual N. The four masked templates use their block counts with
a floor of 128 logical rows in place of the old 512. The compiler emits a
selector for the logical interval inside the larger active block. The
last-row test and the transition end stay at the logical endpoint. Copy
helpers still use the public active set. Extra active positions contain
zero padding where the witness ends. A raw `Desc` uses `active: vec![]`
for the original encoding. Rust struct literals need this extra field.

`compile.rs::search_rows` tries even n from the smallest possible value
through 20. For each n the compiler uses identity tau, tries the ungated
degree bound and one higher, and finds the weakest power-of-two alignment
for each budget. For each blowup and OOD count it searches for the least
q satisfying the integer predicate. The default domain limit is n+b ≤ 24.
Round N−r−e down to the alignment and test D capacity. At a given size
prefer candidates within the estimated 1,390,000 CU VERIFY ceiling,
then maximise A, then minimise estimated CU and proof size. The on-chain
registration cap still applies independently of native validation.

`required_runs()` takes a conservative union of the supports of the
lowered selectors and both endpoints of each copy. Unknown inputs may
take any value. Above 65,536 logical rows it keeps the entire interval.
`compile_active_runs(&runs)` requires this cover to be included in the
provided runs. The row flag implements common inactive rows. Private
per-column holes and the payment's projected guard are design work above.

The core's `masking::below` is called through `solmath-stark-air::eval`
by both the native verifier and the SBF verifier. Both registration paths
use the same validator and interpreter cost. In `prefix.rs` draw independent
streams by column and row from the proof seed. Fill every free base and
ordinary helper position, and every entry of U,V,D. Keep active positions
and reserved successors in the ordinary columns. Use the last n(d+1)
coefficients of D, in tau order. Keep the mask total and weights from
the prefix protocol. Reject on failure of either actual rank or the
two-by-two determinant. `prefix_abort_is_terminal` forces the determinant
failure and checks that the retry wrapper makes exactly one attempt.

### A run layout that always aborts

At N=256 take identity tau, a successor opening, [128,255), d=11, b=15,
q=18 and k=2. This passes registration with 128 free rows, 32 per channel.
The 96 selected positions are [160,256), including the reserved successor
255. All five base rows of the mask observation vanish on free directions.
No tape can pass. `runs_can_leave_the_mask_observation_fixed` checks
registration and the prover abort on a satisfying zero witness. Counts
alone therefore cannot guarantee a usable layout.

The compiler skips sizes with fewer than five available mask weights,
counting all constant terms as one. In `avoid_fixed_mask_and_empty_residue`
it moves that run to 1,024 rows. Restricting activity to the required
[128,129) instead fits in 256. A hand-encoded layout still needs the
actual guard. With an interval ending before a sufficiently long free
suffix and identity tau, both the mask and free sets include that suffix.

## Signed measurements

The following are measured LiteSVM transactions on the release host with
the same three stripped sBPF v3 binaries throughout. SHA-256 values are

    verifier  2c6bfced5d83129b4781ae640b82e2f272a173028e181da3caee2c66946a3be0
    caller    85f64e09f98da48b7f575c9c05404da7e29dc5d560a5e6f1e4f785dce6c433d2
    upload    0beca4de70e0db7426903aa5f706bb2466f9106da36a190404365e47fd2c8e9c

The instruction profiles for Fibonacci give the following counts.
Inclusive gate instructions include the calls to `below`. Instructions
exclude syscall costs. Ceiling figures below are static estimates stored
at registration. REGISTER and direct VERIFY CU are measured separately
after staging. Proving seconds are single wall-time observations for the
seeded proof call, including its guard and excluding witness construction.
AIR is the first twelve hex digits of SHA-256 of the description.

| Layout | VERIFY instructions | Gate inclusive | Mask accumulation |
|---|---:|---:|---:|
| fib-interval | 423019 | 1987 | 38368 |
| fib-runs | 426098 | 5756 | 38368 |
| short-interval | 344711 | 1613 | 28358 |

### Original prefix payment

The existing 4,096-row payment embedding (AIR `35bff357d75a`) produced
a 100992-byte proof in 4.229 s and passed native verification. The same
LiteSVM verifier rejected registration at an estimated VERIFY ceiling
of 1816669 CU. The failed registration consumed 922899 CU and created
no AIR account. Using the existing isolated fixture account test, the
CPI transaction exhausted 1400000 CU, with 1396996 attributed to the
verifier. This measures the old prefix embedding. The grouped 1,024-row
payment calculation above is an estimate.

### Original prefix, A = 512

The original demo descriptions use n=10, b=13, q=21, k=2, d=12 for
Fibonacci and d=27 for the Poseidon2 chain. The original template compiler
uses b=14, q=19, k=2, d=27. The six descriptions come from
`988139c6641163d5760df8182a08e343cdb97aac`.

| Circuit | AIR | N | Est. ceiling CU | REGISTER CU | VERIFY CU | Proof B | Prove s |
|---|---|---:|---:|---:|---:|---:|---:|
| Fibonacci | d755afa7c345 | 1024 | 714837 | 97605 | 605694 | 60576 | 0.887 |
| Poseidon2 chain | e477b38be97a | 1024 | 1155802 | 230464 | 953893 | 74476 | 1.819 |
| allowlist | b0c3023c7ec2 | 1024 | 1087201 | 316207 | 936972 | 61284 | 4.018 |
| claim | 4929b41bb6ee | 1024 | 1156038 | 379859 | 1008101 | 64524 | 4.331 |
| preimage | fcae4d107575 | 1024 | 1030090 | 160849 | 891091 | 61284 | 3.684 |
| range_check | 108cda395be7 | 1024 | 1139085 | 283182 | 993828 | 64920 | 4.065 |

For a controlled comparison `explicit_half_examples` changes just the
encoding of the two demo gates to A=512. The proof lengths are unchanged.
Measured VERIFY used 606550 and 954012 CU against estimated ceilings
719338 and 1160303 CU respectively. Both versions passed the same
mutations of the public input, mask sum, claims, rounds, openings, nodes,
certificate and geometry. The alternate encoding has its own AIR id.

### Intervals and runs

Here fib and chain use the compiler demos at the same logical length as
the original examples. The smaller demo proof sizes include the change
of query count and the compiler's tighter sibling slots. The larger
blowup doubles the demo evaluation domain. Each template adds 200 bytes
from one more transmitted quintic coefficient in each of ten rounds.
The example caller also verified the four interval templates by CPI.
Measured whole transaction CU were 924629, 991182, 901346 and 1003951
in the order of the prefix table.

| Layout | AIR | Logical | N | Est. ceiling CU | REGISTER CU | VERIFY CU | Proof B | Prove s |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| fib-interval | 2139cdcb9f5f | 512 | 1024 | 628625 | 97202 | 569165 | 48184 | 1.657 |
| fib-runs | 635d218bde51 | 512 | 1024 | 637628 | 94898 | 575430 | 48184 | 1.771 |
| chain-interval | 35571fcd99b0 | 512 | 1024 | 1062243 | 227502 | 914146 | 61484 | 3.519 |
| chain-runs | e606be26981c | 512 | 1024 | 1071246 | 228198 | 917802 | 61484 | 4.398 |
| short-interval | a94209fcebbf | 129 | 256 | 525117 | 93503 | 474442 | 41596 | 1.155 |
| short-runs | 22d640e730ff | 129 | 256 | 532520 | 91201 | 477875 | 41596 | 1.298 |
| allowlist-interval | 3ba9a79ed78e | 336 | 1024 | 1069716 | 234701 | 919991 | 61484 | 4.603 |
| allowlist-runs | 10c04e4f7d04 | 336 | 1024 | 1078719 | 232397 | 924414 | 61484 | 4.042 |
| claim-interval | 8c23c3328b98 | 352 | 1024 | 1139410 | 302343 | 992135 | 64724 | 4.694 |
| claim-runs | 440bd8878188 | 352 | 1024 | 1148413 | 306105 | 994177 | 64724 | 5.093 |
| preimage-interval | a171310e4b71 | 128 | 1024 | 1044675 | 161716 | 896860 | 61484 | 4.005 |
| preimage-runs | 00b062a7462d | 128 | 1024 | 1053678 | 162412 | 900745 | 61484 | 3.493 |
| range-interval | ed70ab06decb | 128 | 1024 | 1153877 | 284596 | 1000405 | 65120 | 4.830 |
| range-runs | 74702b70f452 | 128 | 1024 | 1162880 | 286792 | 998615 | 65120 | 5.311 |
| long-interval | f4a09285c566 | 900 | 1024 | 634246 | 104149 | 572571 | 48184 | 2.004 |
| long-runs | 1520db0ea00a | 900 | 1024 | 643249 | 103345 | 575060 | 48184 | 1.915 |
| gap-runs | 3f2b8862c864 | 256 | 256 | 584741 | 114509 | 526550 | 44268 | 1.197 |

All N=1024 intervals use A=922, n=10, b=14, q=19, k=2 and d=12 for
Fibonacci or 28 for the other circuits. The base check is tight with
1024−922−1 = 101 = 5(2+1+2)+4·19. D uses 130 or 290 positions and
needs 80 spare positions. For the paired runs put S equal to the logical
length rounded up to 16. Use [0,S) and [S+16,936). This leaves 102 free
rows after reserving both successors. The split exercises the run gate
inside unused capacity.

Short and long are Fibonacci. Short uses A=163 or [0,144) and [160,177).
Gap uses [2,4) and [200,202), a copy from 3 to 200 and a successor read
at 201. These three N=256 layouts use n=8, b=15, q=18, k=1 and d=11.
They need 92 free rows and 75 spare D entries. Gap frees 250 rows
including rows between two sections of the witness.

The six standard cases stay at N=1024. The 512-row demos and the 336
and 352 logical rows of allowlist and claim already exceed 256. The
other two use POS2. Two fifth powers, a local selector and the equality
factor alone cost at least 25+1+1 = 27 in a low bit. At n=8 this uses
at least 224 selected coefficients, leaving at most 32. Even before
ordinary openings the spare check needs 4q. For n=8 and b ≤ 20 the
threshold formula gives (T1−1)/N1 > 2^−10, so q ≥ 13 is necessary.
This rules out 256 even at the format's maximum blowup. The old prefix
needs N=1024 for 129 logical rows and N=4096 for 900. The interval
reduces both by a factor of four.

### Rank trials and counting bound

`prefix::tests::sampled_guard` uses the release prover rank routine on
2,000 external tapes per description. Hash the concatenation of
`sparse tapes v1`, the 32-byte AIR id and a little-endian u32 counter
from 0 through 1999. Use the transcript samplers for the sumcheck
point, OOD values, batch multipliers and distinct queries. No sampling
attempt was lost. These are 46,000 guard evaluations. The signed proofs
above separately test the actual Fiat–Shamir path. The original and
explicit half encodings share the same matrices at fixed challenges.

For the fresh-block model of ZK-DESIGN, write f = m⁵, δ = f/2²⁵⁶,
P = (f−m) falling k divided by f^k, D₀ = n(n+1)/2 and L₁ = 2^(n+b−2).
A passing tape supplies a nonzero minor for each matrix. Fix those
columns. Restricting positions to runs or a suffix does not increase
the degree of an entry. The ordinary rows across both matrices cost
6oD₀, the mask rows 5d and the denominator-cleared OOD rows 26kN.
Each query variable costs at most 8(N/4−1), with at least L₁−q+1
remaining nodes. Hence the same bound on guard failure applies

    E = (6oD₀+5d+26kN)/m + 8q(N/4−1)/(L₁−q+1)
    Pr[fail] ≤ min(1, (1+δ)^(n+k+4) (E+1/f+1/f²) / ((1−δ)^k P)).

| Descriptions | Count | Free rows each | Measured pass per AIR | Failure bound per tape |
|---|---:|---:|---:|---:|
| Original fib and chain | 2 | 511 | 2000/2000 | < 0.020454 |
| Original four templates | 4 | 511 | 2000/2000 | < 0.009267 |
| Six standard intervals and long | 7 | 101 | 2000/2000 | < 0.009267 |
| Six standard run pairs and long | 7 | 102 | 2000/2000 | < 0.009267 |
| Short interval | 1 | 92 | 2000/2000 | < 0.004330 |
| Short runs | 1 | 93 | 2000/2000 | < 0.004330 |
| Gap runs | 1 | 250 | 2000/2000 | < 0.004330 |

### Reproduction

Verifier and primary matrix source `82e4c5bee7cf5b49ffa8eae76f1b40a6482489f7`.
The subsequent compiler preflight, gap, long and baseline export tests
are included in `8afddb0667228d3f49f3c56c518eca8dcb63d051`. All 14 primary
AIR hashes matched the inputs of the guard sweep after rebuilding the
verifier. The verifier and upload binaries use the normal program ids and
the example caller uses `harness-ids`. Run each host job separately under

```sh
systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
  /usr/bin/time -f '%x %e %M %W' bash -ec "$job"
```

Set CARGO_BUILD_JOBS=2, RAYON_NUM_THREADS=2 and RUST_TEST_THREADS=1.
Use the v1.57 platform tools LLVM bin directory for LLVM_BIN. The builds
produce no deployment keypairs. Equivalent shell commands follow. Lines naming
`aspis-stark-program` or a `*-payment-tests` crate ran in the source repository;
those crates are not included here.

```bash
export STARK_ELF_DIR=$PWD/elf STARK_INPUTS=$PWD/inputs
mkdir -p "$STARK_ELF_DIR"
(
  export CARGO_TARGET_DIR=$PWD/sbf CARGO_PROFILE_RELEASE_LTO=fat
  export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_OPT_LEVEL=2
  export CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=false
  for p in solmath-stark-verifier solmath-stark-example-caller aspis-upload
  do
    flags=()
    if [[ $p == solmath-stark-example-caller ]]; then flags=(--features harness-ids); fi
    cargo +1.95.0-sbpf-solana-v1.57 build --manifest-path "programs/$p/Cargo.toml" \
      --target sbpfv3-solana-solana --release --offline --locked -j2 "${flags[@]}"
    name=${p//-/_}.so
    "$LLVM_BIN/llvm-objcopy" --strip-all "sbf/sbpfv3-solana-solana/release/$name" "elf/$name"
  done
)
sha256sum elf/*.so
stark_test() {
  cargo test --offline --locked --release -j2 "$@"
}
stark_test -p solmath-stark -p solmath-stark-air -p solmath-stark-prover --lib
stark_test -p solmath-stark-air -p solmath-stark-circuit -p solmath-stark-prover -p solmath-stark-explain \
  --lib --test negative --test register --test v2_features
stark_test -p solmath-stark-explain --test description_rules --test description_fuzz
stark_test -p solmath-stark-explain --test proof_cases v2_masked_fib
stark_test -p solmath-stark-gadgets --test templates -- --nocapture
stark_test -p aspis-stark-air-payment-tests --test sparse_layout -- --nocapture
stark_test -p aspis-stark-program --test masked -- --nocapture
STARK_PREFIX_PAYMENT=$PWD/payinputs/masked-payment stark_test -p aspis-stark-prover-payment-tests --test payment_air payment_in_masked_prefix -- --nocapture
STARK_INPUTS=$PWD/payinputs stark_test -p aspis-stark-program --test masked payment_registration_cost -- --ignored --nocapture
stark_test -p aspis-stark-program --test templates -- --nocapture
stark_test -p aspis-stark-program --test sparse -- --nocapture
sha256sum "$STARK_INPUTS"/*/air.bin
stark_test -p solmath-stark-prover --lib sampled_guard -- --ignored --nocapture
export STARK_OUT=$PWD/profiles STARK_PROFILE=fib-interval,fib-runs,short-interval
stark_test -p aspis-stark-program --test profile -- --ignored --nocapture
for trace in "$STARK_OUT"/trace/*-verify
do
  python3 crates/aspis-stark-program/tools/profile.py "$trace" \
    sbf/sbpfv3-solana-solana/release/solmath_stark_verifier.so "$LLVM_BIN" 500
done
python3 -B crates/solmath-stark-prover/tests/test_fixed_tape.py -v
```

For the baseline use a separate source snapshot of the original revision
with the same STARK_ELF_DIR. Run the program templates target there.
Copy only `tests/guard_inputs.rs` into the corresponding program tests
directory in that snapshot. Set STARK_INPUTS to an empty baseline
directory, run `stark_test -p aspis-stark-program --test guard_inputs --
--ignored --nocapture` there and run sampled_guard in the new source
with that same directory. The two original demo proofs come from
`masked_examples` with the original demo bytes.

The table gives host wall seconds and maximum resident set in KiB from
GNU time. Each listed command exited 0 with zero swaps. The signed
matrix and sampling runs were split to add the long and gap cases.
Compilation is included in wall times.

| Job | Seconds | KiB |
|---|---:|---:|
| Compile signed masked test dependencies | 127.53 | 644464 |
| Core, AIR and prover focused tests | 18.68 | 248116 |
| Native checks, 59 passed | 60.81 | 988708 |
| Description rules and mutations, 17 passed | 1.40 | 161508 |
| Gadget templates, 5 passed | 44.50 | 991376 |
| Masked proof diagnostics | 3.41 | 494860 |
| Prefix payment proof and native verification | 80.83 | 564668 |
| Prefix payment registration refusal and CPI fixture | 3.55 | 293500 |
| Payment counts | 69.25 | 663412 |
| Both exact F₃ checks | 13.97 | 986896 |
| Verifier rebuild | 4.49 | 191996 |
| Example caller with harness ids | 0.30 | 163352 |
| Upload | 25.71 | 411928 |
| Signed prefix examples and invalid declarations | 7.21 | 514460 |
| Explicit half examples | 6.23 | 514764 |
| Original templates | 27.11 | 1013152 |
| Current templates | 28.42 | 1013416 |
| Signed 14 layouts and malformed descriptions | 63.37 | 1025920 |
| Three instruction profiles | 4.82 | 262788 |
| Export original AIRs | 0.54 | 130096 |
| Guard on 6 original AIRs | 37.99 | 250836 |
| Guard on 14 AIRs | 83.29 | 251076 |
| Fixed mask counterexample | 6.54 | 493876 |
| Compiler v2_features after preflight, 7 passed | 28.22 | 989008 |
| Signed long and gap cases | 13.75 | 1004668 |
| Guard on long and gap AIRs | 18.20 | 76368 |

`malformed_layouts` checks native and signed registration rejection
codes for one missing free row, bad endpoints and run order, omitted
copy rows, insufficient channel capacity and misaligned xor. Each
positive layout also registers a second legitimate cut. Both verifiers
reject the original proof against the changed id and a mutated claim
against the original id. The registered account stays unchanged.

The first native run failed `rule1_framing` because bit 3 alone reached
Shape validation. Requiring FLAG_PREFIX at header validation restored
the Reserved error (exit 101, 6.47 s, 202444 KiB before the fix).
A type mismatch in the alignment probe was corrected by widening t to
u32. The first combined SBF build lacked a workspace member manifest
when it reached upload (101, 39.59 s, 412240 KiB). Restoring the
workspace manifests resolved it. The baseline snapshot also needed
its declared test files. The first CPI run used the default caller id
configuration and failed with IncorrectProgramId (101, 22.63 s, 1006044
KiB). Rebuilding the caller with harness-ids gave the results above.

## Proof boundary

`proofs/v2/starkgen/StarkGen/Zk/IntervalMessages.lean` records the
gate recursion, degree, Boolean contraction, mask total, terminal
identity and fixed-tape instantiation in a module comment. It names
the unchanged lemmas. At `a40fc4375da` the file SHA-256 was
`e9528800bbea8a3dd543e264d323464e48a8e486be9a02e35cd6247f8771273c`.
In an isolated Lake project with Lean 4.36.0-rc2 the focused command

```sh
timeout 900 lake env lean -j1 -M7000 -DElab.async=false \
  proofs/v2/starkgen/StarkGen/Zk/IntervalMessages.lean
```

exited 0 in 0.35 s, 457656 KiB peak RSS, zero swaps. Lean reads the
comment without elaborating its signatures. There is no new declaration
for `#print axioms`. The existing `StarkGen.Zk.fixedTape` proves the
abstract equality conditional on its hypotheses. Extending the decoder,
scope checks and `registered_concrete` to the new flags, proving the
concrete observation identities and relating the external experiment to
the seeded oracle transcript are separate proof obligations.
