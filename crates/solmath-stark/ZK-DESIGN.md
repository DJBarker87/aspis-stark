# Witness masking for registered AIRs

## Scope of the result

Write M for M31, F for the quintic field and G for its quadratic extension.
For any two satisfying witnesses of the same public input and AIR bytes,
the joint law of the algebraic messages agrees on a common passing
external tape under the hypotheses below. Fixing the tape means running
the prover with those challenges supplied in advance. Conditioning an
actual proof on its derived challenges is a different experiment.

| Part | Evidence |
|---|---|
| Joint model, including the entire G batch | Proved in Lean by `StarkGen.Zk.fixedTape` |
| Interpretation as the algebraic messages of the prefix protocol | Proved on paper below from the rank, terminal, degree and batching conditions |
| Guard distribution for fresh blocks | Exact formula and conditional bound proved on paper |
| Deterministic challenge replay with all inputs covered | Proved in Lean by `StarkGen.Zk.replayPass` |
| Seeded Rust execution, including its visible abort bit | Open. The model needs a source refinement and a joint shared-oracle argument for prior reads, roots, authentication paths, salts, collisions, seed guesses, sampling limits, helper poles, errors, timing and publication decisions. |

[Lean sources and runs](../../proofs/v2/starkgen/StarkGen/Zk/README.md)
give the hypotheses of both theorems. The finite example below tests the
joint law in a smaller model. Payment privacy estimates apply to the
payment construction alone.

### Randomness and execution hypotheses

* In the fixed-tape model, draw all free base cells in M and all free
  ordinary helper cells, D entries and U,V entries in F independently
  and uniformly. The external tape includes every challenge and the q
  distinct query positions. There is no distributional assumption on
  that fixed tape.
* The guard calculation instead draws independent uniform 256-bit
  challenge blocks and applies the transcript reductions. The formula
  conditions on successful OOD and query sampling. The deterministic
  replay theorem uses a common coin law and makes no freshness inference
  from hashing a message.
* The seeded API requires a fresh secret uniform 32-byte seed independent
  of the witness for each call. Keep the trace and seed private and
  never reuse a seed across calls, modes, statements or witnesses.
  Domain-separated SHA-256 expansion and a secret salt per leaf belong
  to the implementation experiment.

For each witness assume successful honest helper construction and a
vanishing Boolean sum for every padding draw. The degree bound must
hold throughout sumcheck. The two ranks and basis test below define a
passing tape. The simulator uses the same public terminal evaluator,
batch multipliers and wire encoding for both witnesses.

### Observable messages

The verifier reads the following data in the order in INTERFACE.md and
`solmath-stark-prover/src/prove.rs`. With N = 2^n, degree d, c columns,
o ordinary openings, k OOD points and z = 0 or 1 for the mask layout, it reads

* the fixed header, C1 root, framed challenge rows, C2 root, and z mask sums in F,
* n round polynomials, each encoded by d elements of F (the running sum fixes
  the linear coefficient), then (o + z)c claims in F,
* kc elements of F, one evaluation using both circle coordinates per column
  and point, and z boundary claims in G on the column batch,
* six elements of G per fold (coefficient four is implied), a folded root
  between folds and N/16 final coefficients in G,
* four original values of each column in its own field, four folded G values
  and three 32-byte salts per query, then three padded multiproofs,
* two G elements per final round (n − 4 rounds) and five M inverses per query.

The final certificate depends on the disclosed final vector, opened values
and public weights. Geometry depends only on query positions. Roots, siblings,
salt disclosures, the Fiat–Shamir history, any prior oracle calls, elapsed
time, errors and failed attempts also belong to the real view. The algebraic
experiment excludes hashes and salts and observes all field messages together.

## Payment reference

In the payment sources, `ACTIVE_ROW_MASKS_24` has 215 set bits. Each helper
has 809 inactive cells, one dependent. The 27 base columns have different
free sets (`is_free_base_cell_24`), with at least 221 free cells including
row 1023. Inactive copy rows may still hold constrained base cells.
The prover balances the sum over inactive rows to zero in every column,
including D, so the batched boundary is zero. The two helper sums and their
inactive parts cancel. D has 280 selected positions, the first 14 of each
16 in blocks 4–19 and 60–63. The other 744 include the balancing cell.
The prover sends the cube sum of ten additive degree-27 masks before eta.
The verifier checks the terminal mask opening plus eta times the terminal
constraint. Three salt families protect unopened leaves under a secret-salt
random-oracle hypothesis.

The payment prover checks 119 M coordinates per base column (seven F
evaluations and 84 fibre coordinates), with balancing, and a 600 by 3,072
F matrix for D and the helpers. In `f5w24_rank.rs`, adding selected D must
increase spare rank by one, adding active helpers after inactive ones must
increase rank by zero and the helper multipliers must be F-independent.
A deficient draw can leave a linear observation outside the noise image.
The prover discards failed attempts, with eight attempts in the payment
schedule. The earlier K experiments in WIDE-MASK, mask_five and fix_mask
use different fields. The 213-row B3 certificate in B3RANK concerns a
different schedule too. In particular `V2Model.B3.Rank.translate` fixes
the openings and inactive helpers under its four rank hypotheses.
That result does not instantiate this AIR.

## Declaration and verifier

Version 2, header flag 1, declares a prefix of N/2 active rows. The verifier
multiplies the whole terminal expression, including helper sums, by
1 − x[0]. Registration accounts for that extra degree in coordinate zero.
Xor offsets must preserve the high bit and every copy endpoint must lie
in the prefix. Next at the last active row can read row N/2, so that row
remains witness data. Circuits ending a recurrence there must switch the
transition off at the last active row. The prover randomises every base and
ordinary helper column strictly after row N/2. Registration reserves the
last two C2 columns as F vectors U,V and the last C1
column as D. No instruction may load these three. The ordinary copy, lane,
sum and degree checks still apply. The mask boundary functional is identically
zero because the active selector excludes padding from the sums.

In coefficient order let h = n(d+1). The final h entries of D, in n
consecutive groups, encode polynomials p_i of degree at most d, constant
first. The other N − h entries are spare. Put M(x) = Σ p_i(x_i).
Send (N/2) Σ (p_i(0)+p_i(1)) before eta, sum M + eta C, and open M(alpha).
Every column also opens at this same linear functional. At coefficient
j = N − h + i(d+1) + l add k_mask eq[j/16] alpha_i^l to
m[j%4][(j/4)%4]. The verifier can advance scaled powers within each block
using O(h) field operations and constant space. Only the configuration
and transcript enter these weights. No new proof slots or Config fields
are needed. Version 1 retains its existing weights and bytes.

## Rank guard and simulator

Let T have s = o + 1 + k + 4q rows over F in coefficient order. Use the
multilinear equality weights after the tau permutation, the mask weights,
the OOD basis and the four residue classes modulo four of the line basis
at each query. The inverse fibre transform gives the four wire values.
For base inputs expand each F output except the 4q base-valued query rows
into five M coordinates. Require full row rank r = 5(o+1+k)+4q over M
on the free cells. This also implies F rank s there, since every F relation
would give an M relation by expanding its coordinates. Require F rank s−1
on spare D after deleting the mask row. Require the two G multipliers of
U,V to form an F basis. Necessary capacities for this guard are N/2−1 ≥ r
and N−h ≥ s−1. For both demos r = 109 and s = 89. The payment prefix has r = 130 and
s = 106. Registration also rejects tau[0] = n/2 − 1 because two query
channels then have no padding. Counts alone cannot
exclude a Boolean challenge selecting an active cell. Reject once on rank
failure. The guard reads only challenges and positions, which themselves
depend on the proof in the real protocol. There is no automatic retry.

### From the algebraic protocol to the Lean model

In `StarkGen.Zk.fixedTape`, `real` and `simulate` have equal probability
mass functions for any common deterministic renderer, including the
identity. The model uses the following coordinates.

1. The map `pad` takes the free base and ordinary helper cells to the
   joint direct observations. With the active values fixed, the actual
   observations add a fixed offset. Full row rank gives surjectivity
   on each column, hence on the product. By `fullRank` the simulator
   can draw this product uniformly. If a helper value outside the
   randomised cells depends on the base padding, first fix the entire
   base trace. Translate the free helper cells by a preimage of that
   extra offset. This translation is a permutation for each base trace,
   so the joint draw stays uniform. Evaluate the remaining functions of
   the padding after undoing the translation.
2. The simulator draws the mask sum and all positive round coefficients.
   In round i the positive coefficients equal the non-mask contribution
   plus 2^(n−1−i) times the positive coefficients of p_i. Earlier masks
   are fixed and later masks sum to constants in the current variable.
   The cube sum is N/2 times twice the sum of the constants plus N/2
   times the sum of all positive coefficients. With one constant free
   and all these powers of two nonzero, `roundOnto` and `roundUniform`
   give the joint uniform law for each ordinary trace. For running claim
   z and coefficients c_j the constant is (z − Σ_{j≥1} c_j)/2.
   `wireUniform` gives the invertible exchange with c₁ for fixed z.
   Repeat in order, updating z by evaluation at the tape coordinate.
3. The terminal check gives the D mask claim as the final running
   claim minus η C(α). This is `endClaim` in Lean. The identity follows
   by induction on the partial sums, starting with the vanishing sum of
   C and using the degree bound to interpolate each polynomial exactly.
   All inputs to C(α) are public or ordinary observations. The spare
   cells of D have zero mask weight. Apply `fullRank` with `spareRank`
   to draw their s−1 observations uniformly after adding the selected
   entries' contribution.
4. Draw a uniform vector Q in Gᴺ. Subtract the projected batch of all
   columns except U,V from T(Q) and express the difference in the U,V
   multiplier basis. The resulting coordinates are T(U),T(V). Indeed,
   for fixed other columns, (U,V) ↦ Q is the bijection `uvBasis`
   followed by translation. Applying T commutes with the column batch
   by F-linearity, which gives the pointwise `batch` premise. Lean's
   `batchUniform` proves the joint reindexing, retaining Q itself.
5. Apply the inverse fibre transform to the direct observations.
   The boundary is zero. The public weights, Q and tape determine the
   two fold polynomials, the folded openings, final vector and certificate.
   Repeated folded indices share a value. This deterministic rendering
   accounts for all N/16 + 4q + 12 fold values in G.

The statistical distance in this algebraic model is zero. Instantiating
the model on Rust requires proofs of the coefficient permutation, helper
construction, interpolation, projection and rendering equations against
the evaluator and opening code.

## Exhaustive finite example

Run `python3 -B crates/solmath-stark-prover/tests/test_fixed_tape.py` from
the repository root. The public statement in this model is that the first
two entries of A sum to zero. The witnesses are (0,0) and (1,2) over F₃.
Write A = (w,−w,p,t) in Boolean order, with p,t uniform. The multilinear
summand is A(X,Y) + (Y−1)(p+t)/2. The correction cancels p+t in the cube
sum and vanishes at α = (a,1). Thus the terminal constraint uses only the
ordinary evaluation. This model checks a sum relation and uses both
inactive cells for padding, with no successor.

With η = 1, add D₀ + X D₂ + Y D₃ to the summand. Combining the two
constant terms leaves one uniform constant and space for a spare D₁.
Every column opens at T(c) = (A_c(a,1), c₀ + a c₂ + c₃), where A_c is
the multilinear extension of c. At a = 2 the padding image has size nine,
the spare covers all three ordinary values, and 1+i and 1−i form a basis
of F₃[i] with i² = −1. The test forms Q = A + D + (1+i)U + (1−i)V and
folds once at 2 with the sum of the two opening weights. Each histogram
key contains the initial sum, both transmitted round constants, all eight
direct evaluations, both components of the six transmitted fold
coefficients and the final scalar. The boundary is fixed at zero.

The two histograms agree including multiplicities over all 3¹⁴ draws
per witness. Fixing padding at zero gives unequal laws over 3¹² draws.
Fixing either U or V at zero gives unequal laws over 3¹⁰ draws in each
case. At a = 0 the ordinary evaluation is the second active entry and
padding has rank one. Counting the messages before rejection gives
unequal laws over 3¹⁴ draws. The toy has no helpers, OOD points, fibre
queries, further folds, certificate rounds, hashes or adaptive sampling.

## Probability of a terminal guard failure

### Proved on paper for fresh challenge blocks

Fix a registered prefix description. Write m = 2³¹−1, f = m⁵,
L = 2^(n+b−2) and B = 2²⁵⁶. Consider independent uniform blocks at
each challenge draw, with the reductions in `SemanticWriter::row`,
`sample_ood`, `sample_affine_g` and `queries`. Condition on the OOD and
query samplers succeeding. This defines a tape even if an actual prover
would stop before the guard.

Here is an exact finite formula for every layout, including layouts with
no passing tape. For a quintic element x of base-m index j (low digit
first), put w(x) = (⌊B/f⌋ + [j < B mod f])/B. Let A range over Fⁿ,
Z over ordered distinct k-tuples in F outside M, and J over ordered
distinct q-tuples of the L indices. Put W(X) = ∏ w(x) over entries of X
and H = Σ_Z W(Z). For each triple construct the free and spare matrices
of the rank guard at α = A, OOD parameters Z and queries J. For an
h-row matrix P define

    full(P,h) = 1 − ∏_{|I|=h} [det(P[:,I]) = 0].

Let R be the product of full(free,r) and full(spare,s−1). Then

    passRank = Σ_{A,Z,J} W(A) W(Z) R(A,Z,J) / (H (L)_q)
    passBasis = Σ_{u,v ∈ F²} W(u) W(v) [u₀v₁ ≠ u₁v₀]
    Pr[guard fails] = 1 − passRank passBasis.

Here (L)_q is the falling factorial. Each OOD counter contributes a
geometric factor independent of the accepted parameter, which cancels
under conditioning. The circle parametrisation is injective since
t = y/(1+x). The query sampler treats all indices symmetrically even
with a draw limit. Both column indices exceed zero, so all four
multiplier components use independent blocks. For uniform field draws
passBasis simplifies to (1−f⁻²)(1−f⁻¹), by excluding the zero first
vector and then its span. The observation matrices have structured
entries, so counting independent random matrix rows would give a
different experiment.

### Bound proved on paper from a single passing tape

One passing tape for the same layout certifies a nonzero minor in each
matrix. Take their product over F, embedding the base determinant. For
uniform field draws before OOD filtering, write the inputs as independent
M coordinates. Clear the OOD denominators as described below. Put
D = n(n+1)/2 and

    E = (6oD + 5d + 26kN)/m + 8q(N/4−1)/(L−q+1).
    P = (f−m)_k / f^k,    δ = f/B.

For the block sampler above the failure probability is at most

    min(1, (1+δ)^(n+k+4) (E + f⁻¹ + f⁻²) / ((1−δ)^k P)).

To see the degree count, a successor coordinate has degree at most the
length of its carry suffix including the current bit. Multiplication of
the equality factors costs at most D in total degree per ordinary row,
including current and xor. The five mask rows cost at most 5d. An OOD
entry has degree at most N/2 in x,y by repeated doubling. Multiplying
the spare row by (1+t²)^(N/2) gives degree at most N in t. For the five
base rows multiply instead by the field norm of this denominator.
Multiplication by each Frobenius conjugate uses a linear coordinate map
on the field element. The four other conjugates therefore add at most
4N to degree N before coordinate projection. These scalings are nonzero
on admissible inputs. Thus the five base rows and one spare row together
cost at most 26N per point.

Each query contributes four rows per matrix of degree at most N/4−1
in its line node. The nodes are distinct. In the circle parametrisation
of `domain.rs`, the doubled exponents in units of 2^(31−n−b) are
1+4j modulo 2^(n+b), so distinct indices give neither equal nor
opposite exponents. Equal real parts would require one of these cases.
Expose the nodes without replacement. At each variable, bound the
chance that the leading coefficient vanishes recursively on previous
variables, then count roots in the remaining set. The degrees along
this recursion add to at most the total degree in each group, with
denominators m and at least L−q+1 respectively. This gives E. A union
bound adds the basis failure. Each block weight differs from 1/f by at
most 1/B, and the admissible OOD mass is at least (1−δ)^k P, giving
the stated factor. For the two demo layouts with o = k = 2 and a
passing tape, the bound is below 0.02046 per draw of the complete tape.
The bound concerns the guard alone. Registration checks capacities,
so use the exact formula when no nonzero minors are known.

### Which abort bit is independent

For fixed public bytes, `Mask::guard` reads only α, OOD points, the two
multipliers and the query indices. Its mask weights use the public
coefficient count and powers of α. Under independent fresh challenge
blocks, even after any message history, the next block has the same law
for both witnesses. Induction therefore gives the tape law above and
the same guard bit for both witnesses in distribution, provided both
executions reach the guard without witness-dependent selection. Applying the
argument to a random oracle requires fresh inputs at every draw or a
separate bound for prior reads and collisions.

For deterministic Fiat–Shamir replay, `StarkGen.Zk.replayPass` proves
the following implication in Lean. Fix the challenge functions. For each
passing tape t let M_t be the messages produced with external challenges t.
Suppose every replay input is public or included in the equal joint law
of M_t, and execution reaches the guard for both witnesses. Let
C(t,x) check that replay on x gives t. By causality the actual pass
probability is

    Σ_{t passing} Σ_x Pr[M_t = x] [C(t,x)].

Each successful run contributes once, since its replay is unique. This
sum is witness independent, hence so is its complement. No equality
on failing tapes is needed. One can condition first on independent
auxiliary inputs if the joint equality holds for every fixed value.

Passing-tape equality of field messages alone does not imply the result
for the seeded prover. In an abstract experiment with witness bit w,
send a uniform field element u and an additional replay input u+w.
Each input separately has the same law for either witness. If replay
takes the difference and only challenge zero passes, the pass
probabilities are one and zero. This refutes the inference even with
equal marginals for the additional inputs. The example makes no
prediction about SHA-256.

In the seeded execution the prover hashes C1 before constructing the
helpers, C2 before the later challenges and the folded root before the
second fold challenge. A bound for a random oracle can use a coupling
to fresh blocks. If the two executions for witness w (oracle and fresh
blocks) disagree on the guard outcome with probability at most ε_w,
the difference of the real pass probabilities is at most ε₀ + ε₁ by
the triangle inequality. Bounding ε_w requires accounting for repeated
inputs and earlier exits, including helper poles. Conditioning on
reaching the guard can itself select different tapes.

The prefix API makes one attempt and returns `ProveError::Guard` for
rank failure, sampler rejection or a transcript error. The retry helper
only repeats `Rejected`. This fixes the attempt count at one for valid
prefix calls and gives no additional draws after failure. Helper poles,
earlier exits, timing and real publication probabilities belong to the
shared-oracle and implementation problem.

## Soundness and costs

The registered relation is the gated prefix relation. Changing the header
changes the AIR hash. The verifier still checks the initial sum, each round,
the terminal identity and all batched openings. The prover guard makes no
soundness assumption about malicious provers. In StarkGen/Config.lean,
ErrorBound sums fifteen rowCost terms, including eta = L a, masked = n dR L a,
kappa = (openings + k)L a and affineBatch = ((cols−1)K₀ + 2L)b.
Use the actual dR, columns, openings including the mask, helper counts,
domain and queries in rule 14. Padding columns do not add helper sums.
The numeric predicate is unchanged. A Lean refinement must identify the
new gated summand, active copy relation, zero boundary and mask contraction
with the model before applying a source-level soundness theorem.

In `StarkGen/AirModel.lean` the instantiation must supply `Air.terminal`
with the prefix gate, `Air.inactive` identically zero, the mask slot of
`Air.weight` with the powers above and `Air.maskTotal` with the additive
cube sum. Treating D as a multilinear trace and summing all its entries
would include the spare entries and give a different mask. The written
simulation assumes an honest prover and supplies no soundness reduction.

### Planning estimates

Initial estimates use the instruction profiles in the program's INTEGRATION
and the layout formula with three slots of q(n+b−2) nodes. Times are planning
estimates in seconds for one attempt, dominated by encoding and hashing.
The first two circuits occupy 512 active rows and add one C2 column to the
existing demos. A payment-sized prefix needs n = 12 for the even-log shape,
two extra C2 columns and selectors adapted to 2,048 active rows.

| Circuit | n,b,q,d | Rows, columns | Bytes | Prover s est. | Verify CU est. | Register CU est. |
|---|---|---|---:|---:|---:|---:|
| Fibonacci | 10,13,21,12 | 1024,5 | 60576 | 5–20 | 620000 | 140000 |
| Poseidon2 chain | 10,13,21,27 | 1024,30 | 74476 | 10–40 | 1000000 | 500000 |
| Payment size | 12,11,25,28 | 4096,32 | 100992 | 20–90 | 1500000 | 1400000 |

The payment row is a sizing example outside the estimated transaction
budget. Its sparse active mask, coefficient positions, copy sums and hash
binding differ from the prefix description. Existing payment proofs still
require PaymentZk.

### Measurements

Signed LiteSVM 0.16.0 transactions using verifier ELF SHA-256
`af1827284b46596fd38b857399c950b69fc7894e6030323fb656c6753d61a2b9`.
Times are single native release attempts. The ceiling is a static estimate.
The final row gives CU consumed at failure. Its verify figure is a separate
CPI test with a fixture account because registration created no account.

| Circuit | Added rows at fixed active capacity | Added columns vs fixture | Bytes (change) | Prover s | Register CU | Verify CU | Ceiling CU est. |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fibonacci | 512 | 1 | 60576 (+1780) | 1.451 | 102063 | 605653 | 713597 |
| Poseidon2 chain | 512 | 1 | 74476 (+1780) | 2.711 | 365978 | 953762 | 1192994 |
| Payment embedding | 3072 | 2 | 100992 (+35620) | 3.802 | 1400000 failed | 1400000 failed | 1910815 |

The first two byte deltas compare to unflagged 1,024-row fixtures,
which have twice the active capacity and one unused C2 column already.
The payment delta compares to the 65,372-byte original AIR proof.
The embedding preserves 1,024 payment rows, adds 1,024 unused prefix
rows and reserves the other half for the successor and padding.

The prefix gate adds 500 estimated CU. The estimated weight charge is
2,000 + 600 n(d+1) CU. Instruction tracing on fresh proofs attributed
38,368 and 82,318 instructions to `accumulate` for the two demos.
[NOTES.md](NOTES.md) gives the associated measurements.
