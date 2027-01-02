# Translation interface for the fresh masked prover

The source pin is `archive/aspis-stark-fix` at
`d13ac37aa2b058d6f49932ff825d7b0d52280eac`. Paths below start at
`crates/solmath-stark-prover/src` (P), `crates/solmath-stark-air/src` (A),
`crates/solmath-stark/src` (V) and `crates/solmath-stark-circuit/src` (C).
Filenames with prefix S refer to the `solmath-fields` 0.1.0 source
directory `src`. Each row specifies a function postcondition for the
translated program. A named phase restricts the postcondition to that
part of the function. The Lean names are relative to
`StarkGen.Zk.Prefix.Seeded.SourceModel.Variable` or its enclosing
namespaces.

## Quantifiers and observable result

Fix a registered masked description, its exact bytes, legal canonical
public pieces with admissible count, a valid base witness in row order,
an empty extra C1 slice, checked mode and sufficient memory for the
target architecture. The context uses the quintic generator for ξ, the
canonical base embedding and the registered row and opening geometry.
Use one fixed function f on byte strings throughout,
with f(description) pinned in the prior. Hashing means querying f on
concatenated bytes. The probability theorem then averages over the
remaining table and independent uniform seeds. Instantiating the oracle
with a concrete digest is a separate assumption.

Let L be the number of leaves in each tree and m the number of program
positions from [the count formulas](CAMPAIGN.md). For each seed s and **every** choice z of the three auxiliary words and
m initial slot words, form

    y = Shared.once (writesAt c.reg c.hm) (run c w) f
          ((seedSplit m).symm (s,z))
    (b,u) = layout d y
    x = b.2
    result = if Requests.flagged c wPolicy reject j x then Guard
             else Requests.restart
               (report c.header (indices x) (compact u) (output c w b))

Here w = wPolicy j. Use the active pole test below for reject j.
Only bytes and the public error discriminant cross the boundary.
The per-seed postcondition is equality to result, independent of z.
[onTape](SeededEarlyObserver.lean) and
[rendered](SeededObserver.lean) then give the caller input.
[average](SeededTrial.lean) restores the uniform tape distribution.

The original [fresh_campaign](SeededWrapper.lean) accepts exactly the
law of `trialAt` and its original publication map. For literal application
one must also equate result to the unmapped report on every live trial
(or prove equality of the projected laws). In particular a Slot there
would **stop** the loop. The fixed source maps Slot to Guard and may
stop helper construction early. Use [Requests.model](SeededModel.lean),
checked clause at Q = 1, for that wrapper and arbitrary Q for repeated
requests. This incorporates both changes before retry selection.
`fixed_request` supplies the original theorem with its instruction
premise discharged.

## Entry, representation and resources

| Rust target | Required input/output fact |
|---|---|
| A/validate.rs `validate` | For admitted bytes the decoded fields satisfy `validOk`, including the applicable layout and helper constraints. |
| A/air.rs `view` | Every borrowed field and slice denotes the corresponding decoded part of the same bytes. |
| A/builder.rs `decode` | The owned description has the same protocol, domains, tables, instructions, slots, row layout and public types as the view. |
| A/register.rs `scope` | Success supplies `scopeOk` on that description. |
| A/register.rs `scope_lanes` | Success together with validation supplies `Scope`, including the copy and helper restrictions. |
| A/register.rs `config_ok128` | True implies `(configOf d).withM31.ok128 = true`. |
| A/register.rs `register` | Success supplies `Registered` and `Scope` and respects the 10,239-byte public buffer limit. Registration is an external precondition of the prover call. |
| P/air.rs `concat` | Returns the ordered concatenation of the supplied slices. |
| A/eval.rs `check_publics` | Accepted bytes decode to the field inputs and Boolean gates in c, with the registered widths and canonical representatives. |
| P/air.rs `config_from_air` | Given the pinned digest, the configuration denotes `cfgOf d`, its geometry and the matching `Binding` with those public bytes. |
| V/config.rs `Config::validate` | The above configuration passes all general prover checks. |
| V/layout.rs `Layout::try_new` | Returns the field offsets and total length of `proof`, with every checked length representable. |
| P/prefix.rs `prove`, entry | Seed mode, the matched view, owned description, config, publics and canonical rectangular base pass all entry checks. |
| P/prove.rs `prove_timed` | For these inputs dispatches to the checked inner prover and preserves its result. |
| P/poly.rs `par_ranges` | Successful threads return the contiguous partition in index order, preserving each thread's local result including errors. |
| P/prove.rs `prove_inner`, storage | With the stated allocation resources all vector sizes, offsets, slices, shifts and index casts are defined and every required allocation succeeds. Apply this same local safety postcondition separately to each allocating callee below. |

## Fields, randomness and commitment inputs

| Rust target | Required input/output fact |
|---|---|
| S/m31.rs `M31::new` | The accepted word represents its canonical residue in M. |
| S/m31.rs `M31::try_inv` | Returns None exactly at zero and the multiplicative inverse otherwise. |
| S/quintic.rs `Quintic::mul` | Canonical input coordinates give the coordinates of the product in F. |
| S/decic.rs `Decic::mul` | Low and high halves give the model's quadratic pair product `mul`. |
| S/quintic.rs `Quintic::try_inv` | Returns None exactly at zero and the inverse in F otherwise. |
| S/quintic.rs `ordinary_sample_f` | The little-endian digest reduces to `scalar`. |
| S/decic.rs `ordinary_sample_g` | The ordered digest pair reduces to `quad`. |
| S/quintic.rs `circle_point_from_param_f` | At a reduced parameter the optional result agrees with `point`, including the subfield and denominator tests. |
| S/quintic.rs `Quintic::to_le_bytes` | Returns `putF` of the represented value. |
| S/decic.rs `Decic::to_le_bytes` | Returns `putG` in low then high order. |
| P/poly.rs `lift` | Represents the embedding M → F. |
| V/hash.rs `Digest32::digest_into` | Overwrites exactly the output array with f applied to the concatenation, as for P/hash.rs `Sha256::digest` under the oracle abstraction. |
| P/mask.rs `below_limit` | True exactly below B − (B mod f₅), where B = 2^256 and f₅ = (2^31 − 1)^5. |
| P/prefix.rs `draw` | Uses `encode (.cell s address counter)` for counters 0 through 255, returns the first accepted reduction, and returns Rejected on exhaustion. |
| P/prove.rs `SaltSeeds::from_seed` | Returns the three `Packet.branch` answers for C1, C2 and folded, in that order. |
| P/commit.rs `salt_at` | Returns the `Packet.salt` answer for the branch seed and little-endian 32-bit leaf index. |
| A/sparse.rs `Air::intervals` | Enumerates exactly `intervals d` with exclusive upper endpoints. |
| A/sparse.rs `Air::reserve_next` | The Boolean equals `reserveNext d`. |
| P/prefix.rs `padding` | The returned bitmap is true exactly on `freeRow d`. |
| P/poly.rs `row_of` | The digit permutation returns `logicalIndex d j` for coefficient j. |
| P/poly.rs `to_coeffs` | The j-th coefficient is the input at that permuted row. |
| P/prefix.rs `prove`, C1 | Free base cells take coordinate zero of their draws and the last column D takes full draws at every row, matching `write` and `Arrays.unpack`. |
| P/prefix.rs `prove`, C2 builder | Ordinary helpers are padded only on free rows and U,V on all rows at their global column addresses. With no table the pre-padding C2 array is zero. |

For each field operation reached through an optimized path the local
contract is equality in its represented field on the caller's input
range. Instantiate separately for S/quintic.rs and S/decic.rs
`add`, `sub`, `double`, `mul_add` and the mixed products used by
the caller, and for S/quintic.rs `red1` and `red_u64` with their
respective output ranges. This includes intermediate overflow bounds.

## Table, constraints and guard

| Rust target | Required input/output fact |
|---|---|
| P/air.rs `row_claims` | For an active row returns opening-major values of the model trace at its configured row offsets. |
| P/air.rs `bits_point` | Encodes that Boolean row in the coordinate order of `bitPt`. |
| A/logup.rs `logup` | Each repetition's output at helper h is `logupOut` with the selected cells, public gate, activity and challenge pair. |
| P/air.rs `RowMachine::run_inner`, checked solve | With helper output enabled, a nonzero activity and zero slope return Rejected. Otherwise emit the affine solution `solve`, zero for zero slope, into the originating helper column. |
| P/air.rs `RowMachine::run_checked` | Calls the inner interpreter with pole failure enabled and returns its result unchanged. |
| P/air.rs `try_build_helpers`, error | Rejected iff some executed active row and repetition has nonzero activity and zero slope. This predicate depends only on the statement, witness and four pre-C2 draws. On a present frame it implies failure of `safeAt` for `checkedPlan`. |
| P/air.rs `try_build_helpers`, success | Writes exactly `builder` for the checked placement, with untouched cells zero. Prove this also if a guard factor vanishes outside the executed denominators. |
| A/eval.rs `evaluate` | For the registered program on legal claims, point, challenges and publics, returns the model `result` at the corresponding environment. |
| P/air.rs `AirEvaluator::evaluate` | Invokes that evaluation with the concatenated public input and the supplied claim order. |
| P/prefix.rs `Mask::mask_sum` | Returns the initial masked Boolean sum of `Parts.rounds`. |
| P/prefix.rs `Mask::mask_at` | Returns the selected mask polynomial evaluated at the supplied point. |
| P/prefix.rs `Mask::mask_weights` | Returns the coefficient functional for the mask observation in `observations`. |
| P/prefix.rs `Mask::boundary_weights` | Returns the all-zero boundary functional. |
| P/prefix.rs `rank` | Returns the span dimension of the input columns over F, including early return at full height. |
| P/prefix.rs `ranks` | Returns the two dimensions and target heights of `rankGuard`. Account for coordinate rotation, M columns embedded in F, free-row permutation and the spare coefficient cutoff. |
| P/prefix.rs `Mask::guard` | Accepts exactly the nonzero U,V determinant and both full ranks in `rankGuard`. |

The pole test above is the Boolean reject j in the per-seed statement.
It is evaluated on the four pre-C2 draws even if later tape cells are
unused. The guard polynomial includes zero and factors for disabled
links. Only the implication from a detected pole is required. A missing
frame, failed private sampler or failed rank already yields Guard.

## Trees and transcript

| Rust target | Required input/output fact |
|---|---|
| V/heap.rs `filled` | With the allocation precondition returns the requested length filled with the supplied value. |
| V/domain.rs `fibre_point` | At the configured correction and index u returns `fibre d u`. |
| V/domain.rs `line_node` | Returns `node d u` at that index. |
| P/poly.rs `Domain::eval_block` | Each output is the input coefficient vector dotted with `basis_at` at its absolute index. |
| P/poly.rs `phi_inverse` | On four channels returns the four ordered evaluations in `inverse`. |
| P/commit.rs `fibre_leaf` | At a valid index returns `leafAt` for the respective C1 or C2 lanes in point-major order. |
| P/commit.rs `folded_leaf` | At index i in the first quarter returns the four `opened` values for 4i in wire order. |
| P/commit.rs `leaf_hash` | Returns f on bytes 0x10, tree tag, leaf and salt in that order. |
| P/commit.rs `parent_hash` | Returns f on bytes 0x52, 0x02, left digest and right digest in that order. |
| P/commit.rs `Tree::from_leaves` | Each successive level is adjacent parent hashing, laid out as in `nodeIndex`. |
| P/commit.rs `commit_fibres` | The tree has L salted leaves equal to the individually encoded fibre leaves and their `tree` parents. |
| P/commit.rs `commit_folded` | The tree has L salted leaves, using folded payloads for i below L/4 and 160 zero bytes for all other i. |
| V/semantic.rs `seed` | For hash binding and admissible public pieces returns the answer at `first` position zero, including domain, binding flag, AIR digest, length, public bytes and C1 root. |
| P/sumcheck.rs `record` | Produces tag, four-byte little-endian length and payload as in `record`. |
| P/sumcheck.rs `SemanticWriter::row` | Appends that record and implements absorb, draw and advance with the row number and suffixes of `first` or `stage`. |
| P/sumcheck.rs `prove_rounds` | Each round writes `roundBytes`, returns its sampled alpha and updates `running`. For a valid witness with successful helpers the boundary comparison passes. |
| P/sumcheck.rs `claims_at` | Returns the semantic point-major portion of `claims` in base, C2, D column order. |
| P/prove.rs `prove_inner`, final check | The appended mask claims are the mask observations on those columns and the last sumcheck value equals the mask claim plus eta times the evaluator result. |
| V/transcript.rs `sample_ood` | Absorbs the claims record, tries the indexed counters of `needPoint`, returns None on exhaustion or duplicate points and otherwise advances with `counters` and returns `ood` points. |
| P/poly.rs `ood_eval` | Given the generated basis, evaluates that column at the selected OOD point as in `pointWeight`. |
| V/transcript.rs `Transcript::new` | Returns the state at `stage`'s opening-domain transition, including the variant. |
| V/transcript.rs `Transcript::absorb` | The next state hashes the old state, row header and payload as in `chain`. |
| V/transcript.rs `Transcript::block` | Returns the suffix-1 digest of the absorbed state and advances using suffix 2. |
| V/transcript.rs `Transcript::scalar_f` | For the ordinary mode returns `scalar` of that block with the same advance. |
| V/transcript.rs `Transcript::scalar_g` | For ordinary mode returns `quad` of the two indexed blocks with one advance. |
| V/transcript.rs `Transcript::sample_affine_g` | Returns first weight one and indexed pairs for columns 1 through c−1 as in `weight`, with one advance. |
| V/transcript.rs `Transcript::queries` | Returns the distinct accepted indices in `scanQueries` order or the exhaustion error, advancing by `queryCount` blocks including the extra block at an eight-draw boundary when available. |

## Opening, serialization and publication

| Rust target | Required input/output fact |
|---|---|
| P/prove.rs `prove_inner`, batching | The G coefficients are `batched` applied to `rawBatch` and the initial scalar product equals `claim`. |
| P/opening.rs `materialize_weights` | Produces `material` in coefficient order, including the mask contribution. |
| P/opening.rs `round_poly_gf` | All seven coefficients agree with `roundPoly` on the batch and embedded weights. |
| P/opening.rs `round_poly_gg` | The second round has `roundPoly` coefficients on the first folded pair. |
| P/opening.rs `round_bytes` | Serializes indices 0,1,2,3,5,6 as in `roundWire`. |
| P/opening.rs `fold_g` | The output equals `fold` at the given challenge. |
| P/opening.rs `fold_f_to_g_dual` | The output equals `dual` on the embedded F vector. |
| P/opening.rs `fold_g_dual` | The output equals `dual` on the G vector. |
| P/prove.rs `distinct_sorted` | Returns the increasing unique indices for the respective `selected` set, including quotient by four in the folded case. |
| P/commit.rs `Tree::multiproof` | Returns exactly the concatenated sibling digests of `slot` in level and index order. |
| P/prove.rs `prove_inner`, capacity | After the guard, an overlong slot returns Slot. Otherwise each slot is padded with zeros through `32 * cap` bytes as in `pack`. |
| P/prove.rs `geometry_hints` | Emits five little-endian `hints` per query, using zero for missing inverses. |
| V/fold.rs `checked_geometry` | On those hints succeeds precisely on `geometry`, returning the represented inverses and line values. |
| V/weights.rs `powers_f` | Returns the ordered powers of rho for the configured query count. |
| V/fold.rs `projected` | With r = wᵢ/4, returns the four circle blocks r·(1, iy, ix, ix·iy) and the line pair r·(1, iz) using the corresponding inverse hints. |
| V/fold.rs `joint_base_g` | On the generated openings, batching weights and projection returns the four first-fold channels summed across queries with the circle projection and across columns with g in claim order. |
| V/fold.rs `line_sums_and_cubic_g` | For the projected weights and merged openings, the returned rhs2 is the sum of `lineValue`. |
| V/fold.rs `finish_relation_round_g` | On each actual wire round returns `finishRound` at its challenge. |
| P/prove.rs `prove_inner`, certificate | The row-49 payload is `row49`. Each successive pair is `certificate` for the updated vectors and each update is `step` on the current row's scalar. |
| P/prove.rs `prove_inner`, success | With successful subcalls the exact returned slice equals `proof` including magic, reserved zeros, roots, opening bytes, nodes, certificate and hints. |
| P/prefix.rs `prove`, inactive positions | For any fixed f, changing spare initial words, unissued suffixes after an error and unused counter answers leaves the published result unchanged. Every executed hash uses the matching active key. Reordering or omitting private reads preserves all later answers under f. |
| P/air.rs `prove_air_config` | On checked masked input maps Rejected, Transcript and Slot to Guard and propagates all other results. Neither Unsatisfied nor FinalCheck is a retry. |
| P/air.rs `prove_air` | Under the entry conditions, erasing timings gives the per-seed result defined above. |
| P/air.rs `try_prove_air_fresh` | With successful draws the projected outcome is `check` with a fresh empty seen list, Config before a duplicate attempt, and only Guard continuing through at most eight attempts. Ignoring padded steps gives the same result and next caller state. A failed draw instead returns Seed immediately. |
| P/air.rs `prove_air_fresh` | The infallible adapter preserves that projected result for the same draw stream. |

The two relevant changes in `1f81a0d1e7b` match this interface.
C/compile.rs `folded_multiproof_nodes(q,d2)` adds two nodes with
saturation to `multiproof_nodes(q,d2)`. C/compile.rs `protocol` uses
d2 = k+b−4 there. The full depth is d2+2, so the outer two levels
each need one sibling. The theorem uses the supplied capacities even
for other registered descriptions. P/air.rs `RowMachine::run_inner`
returns Rejected before C2 commitment on an active pole. That error
and the later capacity failure both reach Guard in `prove_air_config`.
The two satisfaction checks remain separate obligations. The Lean
[self-check equalities](SeededChecks.lean) apply on safe frames.
On an unsafe frame without a detected pole, discharge the same checks
using the actual nonvanishing active denominators.
