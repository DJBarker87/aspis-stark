# Author-declared mask placement

## Relation and openings

An author who sets FLAG_DECLARED chooses the two linear functionals below.
The bytecode still defines every equation, row selector and helper sum. There
is no global gate. The prefix, interval and run modes instead supply a gate,
padding policy and two reserved hiding columns. With neither mode selected
the verifier uses zero weights, even for an older AIR with mask slots.

Write N = 2^n, d for the sumcheck degree, and r(j) for the row obtained by
permuting the base-four digits of coefficient j by tau. A declaration chooses
distinct positions J(i,l) for i < n and 0 ≤ l ≤ d, and a boundary bitmap B
in coefficient order. For each column v put

    M_v(x) = Σ_i Σ_l v[r(J(i,l))] x_i^l
    B_v    = Σ_j B[j] v[r(j)].

The prover commits D in C1. Before eta it sends the claimed cube sum
(N/2) Σ_i (p_i(0) + p_i(1)), where p_i is term i of M_D. Sumcheck uses
M_D + eta C with the ordinary bytecode summand C. The terminal check uses
the mask claim on D. Every column opens at the same mask functional.
The G boundary claim is B applied to the affine column batch. It has
coefficient one, and mask claims have coefficient kappa^(1+n_open).
The verifier absorbs the boundary before kappa. Honest payment columns
have zero boundary. The verifier authenticates the claimed value through
the opening argument. A circuit needing a particular sum must enforce it
in its equations.

## Wire and registration

Version 2 flag 32 excludes flags 1, 8 and 16. Flags 2 and 4 retain their
meanings. Append the following bytes to Shape immediately after tau, with
integers little endian. Lengths include the suffix. Hash the complete
description as usual. No existing encoding, AIR id or proof offset changes.

| Field | Encoding |
|---|---|
| kind, groups | two u8 values |
| boundary dictionary | groups strictly increasing u16 words, 1 to 16 words |
| boundary indices | N/16 bytes, each below groups, every word used |
| positions for kind 0 | one or more (start block u16, stride in blocks u16, round count u8) records to end of Shape |
| positions for kind 1 | exactly n(d+1) strictly increasing u16 indices, round first, then increasing power |

Bit s of word number indices[b] is B[16b+s]. Require n ≤ 16, zk = 1,
one C1 extension D at the last column and no bytecode load of D. Keep
the ordinary registration rules, including scope, degree, helper use,
tau, openings, numeric predicate and program cost. Reject unknown kinds,
out-of-range positions, partial records and trailing data.

For kind 0 require d+1 = 2w with 1 ≤ w ≤ 16. Each record generates
count rounds with first blocks b = start + stride t for 0 ≤ t < count.
Require count positive, stride ≥ 2, n rounds in total and ordered disjoint
pairs (b,b+1) within the trace. Take the low w slots of each block and
skip the remaining 16−w. For challenge x, combine the two high equality
weights as k_mask (eq[b] + x^w eq[b+1]), then multiply this value by
x^s for each low slot s < w and add the product to that slot. Kind 1 permits irregular
gaps at the cost of a separate equality product per coefficient. Distinct
encodings give distinct transcript domains even for equivalent maps.

The payment uses (4,2,8) and (60,2,2), w = 14. The two records occupy
10 bytes against 560 for the explicit table. For tau = (3,4,2,0,1),
B[j] is the complement of ACTIVE_ROW_MASKS_24 at r(j), with 12 distinct
words. A group sum of eq[b] per dictionary entry suffices for all 16
boundary slots. These bytes define B directly. Agreement with an intended
copy set is an author obligation. A different B changes the functional
the verifier opens and leaves the bytecode copy equations intact.

## Soundness and hiding

Erase the suffix and its flag for the semantic description d₀, retaining
the mask slots and all protocol counts. Use version 1 if no flags remain.
Keep the full AIR id for transcript binding. In StarkGen.Bytecode the
premise MaskDegree requires that for every fixed point, coordinate and row,
the weight as a function of that one coordinate is representable by a
polynomial of degree at most d. Linearity in the committed column alone
does not imply this. Each chosen row contributes a power with exponent
at most d or a constant on that slice. The inactive weights are fixed
elements of G. Neither disjointness nor rank enters this degree argument.

Apply registered_model with these ZkWeights and the concrete fields and
geometry from registered_concrete. For every registered, scoped d₀,
public environment, scan and interactive prover, the probability over
the model coins of Unexplained for airOf and relOf at those weights is
at most 2^−128. The proof obligation for the implementation includes
decoding to d₀ and the declared maps, matching the cube sum and terminal
and proving that the grouped contraction computes those same weights
under tau. The interactive bound has no Fiat–Shamir or campaign conclusion.

For hiding the author must give a sampler and show that every draw preserves
the relation, including successor and xor reads, helper construction and
balancing. For any two satisfying witnesses of one public statement, the
joint law of all algebraic messages on each common passing external tape
must agree. In a linear simulation the witness-dependent translations
must lie in the free image conditional on earlier disclosures, including
rounds, boundary and both coordinates of every revealed batch projection.
A sufficient full-batch criterion is in ZK-DESIGN.md. The payment uses a
different projected criterion, described in SPARSE-MASKING.md. Its two
constrained helpers cannot serve directly as the independent full vectors
in StarkGen.Zk.fixedTape.

The payment balances inactive sums in all columns, using a spare D cell.
Its prover checks the 119 base coordinates per column and the joint
600 by 3,072 F matrix on actual challenges. Adding selected D must raise
rank by one, adding active helpers last by zero, and the two G helper
multipliers must be independent over F. The author must connect the extra
dimension to the terminal mask, justify the round distribution, and
account for sampling, salts, commitments, shared-oracle history, adaptive
challenges, retries, aborts, timing and publication in the real protocol.
Registration certifies none of these distributional properties.

## Model and implementation

[Declared.lean](../../proofs/v2/starkgen/StarkGen/Bytecode/Declared.lean)
defines Placement on logical rows. Its position is r(J(i,l)) and its
boundary at r(j) is B[j]. The argument in `declared_degree` fixes all
coordinates but one and sums either zero, a constant or the polynomial
X^l for each assignment. Taking the degree of a sum preserves the upper
bound d. The proof term for `registered_declared` supplies that lemma
and `description_codes` to `registered_model`. This changes the concrete
choice of weights in `registered_concrete` and preserves its quantifiers,
coin law and event. Unexplained means acceptance without a solution and
a valid extracted trace agreeing on all base columns. The focused compile
at 5c07b3b6cfb stopped at the missing Bytecode.Model object before
elaboration, so the proof terms and their printed axioms need checking
against the matching import cache.

The missing contraction lemma for the Rust implementation is the following.
For every accepted declaration, every equality table e of length N/16,
every alpha in F^n, k in F and low slot s < 16,
the increment of `m[s%4][s/4]` is

    Σ_b e[b] (B[16b+s] + k Σ_{i,l : J(i,l)=16b+s} alpha[i]^l).

Grouping b by its boundary word distributes the first sum. In a paired
round, terms l = s and l = w+s share the low slot for s < w, so factoring
out alpha[i]^s yields exactly the two-block formula. The explicit loop
adds each term separately. This identity is before the core applies its
fold-position permutation. A source proof must also connect accepted
bytes to Registered and Scope on d₀, carry the full id through the seed,
and connect the opening, interpreter and rejection paths to the model.

## Payment experiment

The Rust builder is `declared_payment` in the AIR payment tests. The
payment prover fixture uses `payment_attempt` with the bytecode evaluator,
the 1,216-byte public projection and the full AIR id. It keeps the payment
prover's base noise, balanced D, padded LogUp helpers, salts, eight-attempt
schedule and actual-challenge guard. All four bound fixtures passed on
attempt zero. The high-level seeded `prove_air` rejects this mode. Other
authors can use `ProveInput` with their own C2 builder and ProverZk.

The two transcript formats require separate tests. The original V2 seed
has binding byte 0 and the full statement, whereas the general seed has
byte 1, the AIR id and the public projection. In the legacy test the
interpreter evaluates the projection of the statement hashed by the core.
In the bound test it consumes the hashed public buffer directly. Each
mode accepted four positives and rejected 4,139 negatives with no verdict
differences against the hand terminal and PaymentZk. The legacy test also
compares `f5w24_one_tx::verify_unobserved`. The negatives are the bit
and noncanonical-word changes at the original diff_v2 sites, both length
changes and three statement swaps. Cross-mode replay failed in both
directions. These are proof vectors, separate from the Pool settlement
tests.

Both encodings agreed with PaymentZk on all 64 equality basis vectors
for three challenge vectors and two multipliers. A direct-sum test also
covers widths 28 through 33, stride six, irregular positions and sixteen
boundary groups. The signed tests rejected 23 registration cases including
the over-budget table, three proof changes through the caller and four
kernel controls. Failed registrations created no AIR and failed CPIs
left the record and registered account unchanged.

### Signed compute

LiteSVM 0.16.0, signature verification enabled, sBPF v3, platform-tools
v1.57, fat LTO, one codegen unit, opt-level 2 and overflow checks off.
The first five rows use the same verifier and example caller. Registration
and the verifying transaction are separate measurements. The 394-byte
verifying transaction reads staged public inputs and a staged 65,372-byte
proof. The caller adds 4,254 CU including CPI and its record update. The
ceiling estimates refer to VERIFY alone.

| Case | Register CU measured | Verifier CU measured | Transaction CU measured | Static VERIFY CU estimated |
|---|---:|---:|---:|---:|
| Zero weights, first transfer | 804,289 | 1,049,732 | 1,053,986 | 1,183,937 |
| Declared transfer, fee 0 | 803,946 | 1,089,217 | 1,093,471 | 1,306,362 |
| Declared withdrawal, fee 37 | 803,946 | 1,091,257 | 1,095,511 | 1,306,362 |
| Declared transfer, fee 37 | 803,946 | 1,088,550 | 1,092,804 | 1,306,362 |
| Declared withdrawal, fee 0 | 803,946 | 1,089,856 | 1,094,110 | 1,306,362 |
| FOLDPIN kernel bench, same bound proof as first transfer | — | — | 997,788 | — |
| FOLDPIN kernel bench, original V2 seed and proof | — | — | 1,001,648 | — |
| [Devnet zero weights](../../docs/DEVNET.md), verifier 28892b9c | 802,698 | — | 1,053,948 | — |
| [Prior grouped placement estimate](SPARSE-MASKING.md#payment-cost-estimate) | — | — | — | 1,293,361 |

The first declared transaction cost 39,523 CU above the historical devnet
figure and 39,485 above the local control. The FOLDPIN benchmark calls
the Pool verifier's `verify_unobserved_with_slices` with the fixed first
statement. For the same proof it substitutes only the initial seed hash
input, using the bound format. The original seed rejects those bytes.
The benchmark includes decoding the fixed statement and excludes the Pool,
registry adapter, return token and settlement. Its transaction cost was
95,683 CU below the example caller's transaction. The deployed verifier
cannot supply a successful same-proof comparison without a transcript
change.

The instruction counts below come from register traces. The general
traces invoke VERIFY directly with 1,216 inline public bytes for profiling
only. That message exceeds the packet budget. The signed CPI measurements
above fit the packet budget.

| Inclusive instructions unless indicated | Zero | Declared | FOLDPIN bound bench |
|---|---:|---:|---:|
| AIR view | 5,560 | 5,560 | — |
| Layout selection | 7 | 26 | — |
| Interpreter evaluator or hand terminal | 275,524 | 275,524 | 221,080 |
| Mask and boundary accumulation | 6 | 41,035 | 33,147 |
| Whole program | 885,445 | 925,982 | 832,932 |

Declaration validation used 1,007 instructions at registration. At VERIFY
the 41,035 include 33,784 for pairs, 7,225 for dictionary decoding,
boundary sums and setup, and 26 for dispatch. Compared with zero weights,
the layout and accumulation added 41,048 instructions. Other instructions
fell by 511 and syscall charges by 1,052 CU on the different proof.
Against the hand kernel, the terminal difference was 54,444 instructions
and the weights difference 7,888. The rest includes configuration,
statement handling, generic loops, hashing and the caller.

The calibrated cost formula adds 5,000 for setup, 150(N/16 + 16g)
for g boundary groups, and n(3,000 + 350w) for pairs or 650n(d+1) for
the table. The 9,067-byte payment therefore adds 122,400 CU for weights
and 25 for description length. Its ceiling is 13,001 above the earlier
grouped estimate. That estimate concerned the payment's own placement.
The global run mode cannot express this payment. The 9,617-byte table
has an estimated ceiling of 1,409,500 and exceeds the program limit
of 1,390,000. The calibrated ceiling is a registration estimate, without
a worst-case instruction proof.

## Pool as client

The Pool currently calls the verifier with the proof buffer, master,
checkpoint, lane, registry, entry and verifier checkpoint
(`programs/aspis-pool/src/pair_forest_w24.rs`, stages 3 and 4).
Keep the Pool's settlement accounts and move any remaining adapter checks
to the caller, including owner, PDA, distinctness, loader, policy,
release, freshness, sequence, lane, checkpoint and canonical decode checks.
The general CPI needs the pinned executable and two read-only metas in
order, the AIR PDA and the bare proof account. The current buffer starts
with an 848-byte afterstate. Stage that separately or reconstruct it from
the next root, changed frontier digest and live state, since VERIFY reads
the whole proof account. The Pool must validate the candidate before
using it and settle the very same state after a successful CPI in the
same transaction.

Encode the public input on chain from the checked request, anchor and
live lane, following `encode_publics` and its transition checks. Write
304 canonical little-endian M31 words. Words 0–40 are the variant, twenty
index bits and twenty carry indicators. Then come fee, asset and amount,
six ten-word digests (anchor, nullifier, recipient, change, next root,
carry frontier) and the twenty live frontier digests. Check the integer
ranges before conversion and all untouched frontier entries. Use
`0x02 || public` as CPI data. Treat a staged public buffer as untrusted.

The projection omits request fields including destination, fee payout,
delivery digest and expiry. To retain full-statement binding, register
a revised AIR with sixteen more base inputs carrying a domain-separated
SHA-256 digest as sixteen little-endian u16 limbs widened to u32. Bind
the canonical full statement and release context, including pool, domain,
lane, sequences and before and after trees. Recompute it in the Pool and
prover. This proposal changes the AIR id and requires fresh measurements.

Pin the verifier id and immutable loader state with the approved release
in Pool policy. Pin the exact AIR id independently of transaction data
and check the canonical PDA, owner, registered header and length.
Immutability requires both the frozen account rules and an immutable
verifier binary. Clear return data, require CPI success and immediately
check the returning program and all 73 bytes of
`ASTKRES1 || air_id || SHA-256(public) || 1`. Replace the old
`binding_24` and returned-afterstate checks by the full context binding
and local afterstate checks. Preserve the external result format if other
clients consume it.

The example caller's 4,254 CU excludes those Pool checks. The largest
measured transaction leaves 204,489 CU to 1,300,000. The static estimate
for VERIFY alone exceeds that working budget by 6,362 CU. Measure the
complete single transaction including custody, nullifier and lane writes
before drawing a settlement conclusion.

The Lean connection needs the new Pool translation and CPI/return-data
refinement, the encoding and full-statement binding theorem, immutable
selection and account-state invariants, and the general verifier's
parser, transcript, interpreter, opening and extraction refinement.
Connect the decoded 139-link AIR, tau and declared weights to the payment
relation and recompose the spend, custody and privacy arguments with the
changed oracle inputs. The FOLDPIN source equalities apply to the old
kernel and adapter.

## Reproduction and evidence

Use release builds with two jobs in separate 6/8 GiB scopes with swap
disabled, checking at least 16 GiB MemAvailable before each job. From
the stark workspace run the payment prover tests `declared` and
`declared_vectors` (the latter with `--ignored --nocapture` and
STARK_INPUTS set). Build the verifier, example caller with harness-ids
and Upload using `programs/solmath-stark-verifier/build-sbf.sh`. In a
separate copy run the payment prover test crate's `bench/prepare.sh` (source repository)
with those same inputs. Put the four ELFs in STARK_ELF_DIR. Run
`aspis-stark-program` (source repository; not included here) tests `ownmask` and `profile` with ignored tests
enabled, STARK_PROFILE set to `plain,own0` and STARK_OUT set. Use
`tools/profile.py` with the matching unstripped ELFs. For the kernel
trace set SBF_TRACE_DIR and filter to the bench program in `payment_kernel`.

| Artefact | SHA-256 |
|---|---|
| General verifier | `22153aa450d5c074fb438ee33ca236db43b40c3550c187565a86be773014ef75` |
| Example caller | `f294650966aa67ea957e9be0a55451b85f9636ba44f3df7c783667bd3c44d321` |
| Upload | `5f0829cb2fb8061f344734b614df163c20c457cc82d6d5a62a698fc8ac49507c` |
| FOLDPIN fixture bench | `15bcc38cbbff2c4030b727391bfeb4a42dd2400f85daa6394433c213eb03a791` |
| Declared AIR | `01742ba47002e98d0dc0879b7c82b09210f41c557a2685493eab1445a975737f` |
| First transfer proof | `4e3e8629694cfccfad75fa78f32bc96de9c068560954766e08483db30e99b925` |

The following runs used the verifier sources at eef4171a532, vector
test at 601926ea362 and signed harness at 88758445cbe. All reported
zero swaps. Times include compilation when Cargo rebuilt dependencies.

| Focused job | Exit | Wall s | Peak RSS KiB |
|---|---:|---:|---:|
| AIR builder regression, 62 passed | 0 | 11.17 | 206,964 |
| Payment basis and malformed declarations | 0 | 58.39 | 460,644 |
| Irregular direct sums, 7866323bb79 | 0 | 0.80 | 173,016 |
| Proof generation, rank guards and vectors | 0 | 64.75 | 519,220 |
| Original differential on cached V2 proofs | 0 | 0.50 | 73,748 |
| General verifier SBF, warm dependencies | 0 | 6.28 | 211,996 |
| Example caller SBF | 0 | 0.84 | 162,472 |
| Upload SBF | 0 | 37.58 | 412,224 |
| Payment bench SBF | 0 | 19.99 | 644,808 |
| General register and verify traces | 0 | 16.79 | 262,240 |
| Signed caller and payment kernel tests | 0 | 1.19 | 264,240 |
| Additional signed declaration checks | 0 | 1.20 | 269,808 |
| Payment kernel traces | 0 | 2.09 | 112,484 |
| Declared.lean import, timeout 900, no axiom output | 1 | 0.10 | 202,732 |
