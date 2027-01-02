# solmath-stark-explain: notes

## Requests to the owners of the three existing crates

None of these is needed for this crate to work: every item below is worked around here by a mirror of the private code, checked against the original by the differential tests in `tests/`. Each request would remove a mirror.

Verifier core (`crates/solmath-stark`):

1. **Make `semantic::read_row` public**, or expose a `semantic_rows(cfg, public, proof)`
   iterator that yields `(row, absorbed, sample, state)`. `src/proof.rs` mirrors the row
   hashing (absorb with tag `0xa0 + row`, sample, chain) to walk the semantic phase one row at
   a time.
2. **Make `verify::batch_claim` public.** It is mirrored to evaluate the first-fold relation
   one query at a time, which is what lets a failure name the query and tree.
3. **Expose a per-tree Merkle walk**, for example `merkle::walk_tree(tree, keys, leaves,
   slot) -> Result<[u8; 32], WalkError>`, with `WalkError` separating a duplicate key, too
   few nodes, a wrong root and non-zero padding. `merged_merkle` returns one `Parse` or
   `Merkle` for all three trees, so the mirror re-walks each tree to name it.
4. **A located-error diagnostic API** in the core, off the on-chain path, such as
   `verify_explained(...) -> Result<(), (Error, Stage, usize)>`. It would remove all three
   mirrors. The on-chain `verify` stays as it is.
5. **Finding F1** (section 1.4): the seed domain limits disagree. Either `Config::validate`
   rejects `seed_domain.len() > 160`, or the format limit drops from 255 to 160 bytes.
6. **Finding F2** (section 1.4): `Config::validate`, or rule 2 of the description format,
   should require `slot_nodes[0] == slot_nodes[1]`.

Description crate (`crates/solmath-stark-air`):

7. **`validate_located(bytes) -> Result<Info, (Error, Located)>`**, with `Located` holding the
   byte offset, section, instruction index and register. `src/desc.rs` mirrors `view`,
   `validate` and `register::scope` for this, about 1,000 lines.
8. **Distinct error variants** where one variant covers several rules. Rule 5 (a write to
   register 0 or 1) returns `Register`, the same variant as rule 4. Rule 9 (`POS2` without
   the Poseidon2 section) returns `Index`, the same variant as rule 8. Proposed:
   `ConstantRegister` and `NoPoseidon`.
9. **`pub fn bits(&ModelConfig) -> u32`** in `ok128`. It is the largest `e` with
   `upper <= 2^-e`. `src/desc.rs` computes it by binary search over `upper_le_pow2`.
10. **Per-instruction CU costs**: a `cu::instruction_cost(air, pc)` would remove the mirrored
    CU accounting used to name the largest contributors to rule 12.

Prover (`crates/solmath-stark-prover`):

11. `ProveError::Unsatisfied { round }` could carry the `(row, constraint)` that
    `air::check_rows` already finds.
12. `prove_air verify` could print the report of this crate instead of `rejected: {Error:?}`.
    This needs the prover to depend on this crate, or the command line to move here.

## 1. Census of failure points

Sources: `crates/solmath-stark` (verifier core, INTERFACE v4), `crates/solmath-stark-air` (description format, validator, registration), `crates/solmath-stark-prover` (prover and `prove_air` command line), all at the commit this branch starts from. "Identifies the cause" means: the returned value alone tells a developer which check failed and where.

### 1.1 Verifier core, `solmath_stark::verify`, in pipeline order

The core returns `Result<(), Error>` with eight unit variants: `Parse`, `Semantic`, `Transcript`, `Relation`, `Merkle`, `Query`, `Allocation`, `Config`. None carries a location.

| # | Stage | Check (source) | Variant | Identifies the cause? |
|---|---|---|---|---|
| 1 | Configuration | `Config::validate` (`config.rs`): `log_rows` even in `8..=20`; `log_blowup >= 1`, `n + b <= 28`; `fold_log_arity == [2, 2]`; `base_cols >= 1`, `c2_ext_cols >= 1`, `cols <= 255`; `1 <= num_points <= 4`, `points[0] = Current`; every xor mask in `1..2^n`; `tau` a permutation; `post_c2 >= 1`, semantic rows `<= 64`; `mask_col < cols`; `sumcheck_degree >= 2`; `1 <= queries <= 64`; `query_blocks >= 1`, `queries <= query_draws <= 8 query_blocks`; `1 <= ood_points <= 4`, `ood_max_attempts >= 1`; `50 + (n - 4) <= 95` | `Config` | No: seventeen conditions share one variant. |
| 2 | Parsing | proof length equals the layout length (`verify.rs` `parse_and_scan`) | `Parse` | No: neither the expected nor the actual length. |
| 3 | Parsing | header magic, variant byte, seven zero bytes | `Parse` | No. |
| 4 | Canonical encoding | every 32-bit word of the regions OOD claims .. first fold round and second fold round .. final message, of every opened C1/C2 leaf and folded leaf is below `p` | `Parse` | No: not the offset, not the field. |
| 5 | AIR binding / seed | `semantic::seed`: at most 12 public-input pieces and a seed domain of at most 160 bytes | `Config` | No, and see finding F1. |
| 6 | Transcript (semantic records) | every semantic row record has the expected tag and size (`semantic::parse_record`) | `Semantic` | No: not the row. |
| 7 | Transcript (ZK mask-sum row) | the mask-sum payload is a canonical `F` | `Semantic` | No. |
| 8 | Sumcheck rounds | every round coefficient is canonical (`semantic::round_eval`) | `Semantic` | No: not the round. A canonical change of a round coefficient is not detected at its round: the linear coefficient is implied by the running claim, so there is no per-round check, and the change surfaces only at row 11. |
| 9 | Claims row | record framing, every claimed value canonical (`decode_f_slice`) | `Semantic` | No. |
| 10 | Constraint evaluation | the evaluator returns `Err` (for an AIR: public-input buffer of the wrong length, a non-canonical limb, a bit input that is not 0 or 1) | `Semantic` | No: reported like a tampered sumcheck. |
| 11 | Terminal relation | `running == C` (no ZK) or `running == mask_claim + zeta C` (ZK) | `Semantic` | No: the same variant as rows 6 to 10. A wrong public input, a wrong circuit, a changed root, round or claim all end here. |
| 12 | Out-of-domain sampling | `sample_ood`: each point found within `ood_max_attempts`, points pairwise distinct | `Semantic` | No: the same variant as a tampered sumcheck, though it is a transcript event of probability about `2^-16` per point at the payment parameters. |
| 13 | Claim batching | `sample_affine_g`, `batch_claim`: allocation only | `Allocation` | Yes (allocation). |
| 14 | Opening transcript | boundary claim decodes as canonical `G` (ZK only) | `Parse` | No; unreachable after row 4. |
| 15 | Query sampling | `Transcript::queries`: `queries` distinct positions within `query_draws` draws | `Transcript` | Partly: the variant is used only here. |
| 16 | Queries (geometry) | `fold::checked_geometry`: hint length, position below `2^(n+b-2)`, each of the five hints per query canonical and the inverse of its coordinate (fibre `x`, `y`, the two line nodes, `2 x^2 - 1`) | `Query` (`Parse` for the length) | No: not the query, not the coordinate; shared with row 17. |
| 17 | First fold | `lhs1 == rhs1`: the first four-to-one fold of all opened columns, batched over the queries with powers of `rho`, equals the folded values at the query positions | `Query` | No: not the query, not the tree. |
| 18 | Final-sumcheck certificate | every certificate coefficient is a canonical `G` (`fold::final_rounds_g`) | `Parse` | No: shared with rows 2 to 4. |
| 19 | Second fold, final message, final sumcheck | `f(r) * (W(r) + lambda Q(r)) == current` | `Relation` | No: not the round; the second fold enters only through this one equation. |
| 20 | Merkle (C1 and C2) | repeated query positions open identical leaves | `Merkle` | No. |
| 21 | Merkle (C1 and C2) | the two slots have the same capacity (`slot_nodes[0] == slot_nodes[1]`) | `Parse` | No, and see finding F2. |
| 22 | Merkle | the multiproof walk finds a node in the slot whenever it needs one | `Parse` | No. |
| 23 | Merkle | the recomputed roots equal the committed C1 and C2 roots | `Merkle` | No: not which of the two trees. |
| 24 | Merkle | the unused part of each slot is zero | `Parse` | No. |
| 25 | Merkle (folded tree) | rows 20, 22, 23, 24 for the folded tree against the folded root | `Merkle` / `Parse` | No. |
| - | Any stage | a fallible allocation fails | `Allocation` | Yes. |

Copy (LogUp) and lookup checks have no separate stage in the core: the `LOGUP` instruction is part of the constraint program and its helper sums are `EMITSUM` terms, so a broken copy argument fails the terminal relation (row 11) like any other constraint.

### 1.2 Description validator and registration, `solmath_stark_air`

`validate(bytes) -> Result<Info, Error>` and `register(bytes) -> Result<Info, Error>` return one of 31 unit variants of `solmath_stark_air::Error`. None carries an offset, an instruction index or a field name.

| Rule | Check | Variant | Identifies the cause? |
|---|---|---|---|
| 1 | framing: length at least 48, magic, version, reserved, `total_len`, directory lengths | `Truncated`, `Magic`, `Version`, `Reserved`, `TotalLen`, `Length` | Partly: the framing variants are specific; `Length` and `Truncated` do not say which section. |
| 2 | field rules of the Shape section | `Shape` (`Length` for the section length) | No: not the field. |
| 2 | field rules of the Protocol section | `Protocol` | No: fifteen conditions share it. |
| 2 | public-input types | `PublicTypes` | No: not the index. |
| 2 | constant pool | `Constant` | No. |
| 2 | Poseidon2 section | `Poseidon` | No. |
| 2 | row sets | `RowSet` | No: not the set, group or value. |
| 2 | LogUp tables, windows and entries | `LogUp` | No: not the table, window or entry. |
| 2 | program header | `ProgramHeader` | No. |
| 2 | non-index instruction operands (`m >= 1`, `k < p`, `len <= 10`, `rate <= 24`, gates, flags) | `Operand` | No: not the instruction. |
| 3 | known opcode; operands inside the section; section ends after the last instruction | `Opcode`, `Truncated`, `Length` | No: not the instruction. |
| 4 | register operands and blocks in range | `Register` | No: shared with rule 5. |
| 5 | no write to register 0 or 1 | `Register` | No. |
| 6 | no read before write | `Undefined` | No: not the instruction, not the register. |
| 7 | output block disjoint from inputs | `Alias` | No. |
| 8 | column, opening, challenge, public (and its type), set, table, constant block, row in range | `Index` | No: nine kinds of index share it. |
| 9 | `POS2` only with the Poseidon2 section | `Index` | No: shared with rule 8. |
| 10 | at least 1 and at most 1024 `EMIT`, at most 64 `EMITSUM` | `EmitCount` | Partly. |
| 11 | `sumcheck_degree` at least the degree bound | `Degree` | No: neither the bound nor the constraint that reaches it. |
| 12 | static CU ceiling at most 1,400,000 | `Ceiling` | No: neither the ceiling nor the contributors. |
| 13 | declared `lanes`, `helpers`, `links`, `link_degree` equal the counts | `Counts` | No: not which count, nor its value. |
| S1 | zero knowledge, one C1 column, mask column last | `ScopeShape` | Partly. |
| S2 | at most 64 helper sums | `ScopeOutputs` | Yes. |
| S3 | `pre_c2 = 4`, `theta_index = 4`, `zc = 5`, `post_c2 + zk = n + 3`; `LOGUP` challenge registers from rows `2j`, `2j+1` | `ScopeChallenges` | No: not which of the five conditions. |
| S4 | one table, one `LOGUP` with `k = 2`, window and helper provenance, both outputs emitted, entries paired | `ScopeCopy` | No. |
| S5 | paired entries have equal conditions | `ScopeConditions` | No: not the entry. |
| S6 | (no check beyond rules 11 and 13) | - | - |
| S7 | `links < p` | `ScopeCopy` | No; unreachable. |
| 14 | `config_ok128`: `WFc`, side conditions, `upper <= 2^-128` | `Security` | No: neither the bits reached nor the nearest passing configuration. |

### 1.3 Prover, `solmath_stark_prover`

| Error | Raised when | Identifies the cause? |
|---|---|---|
| `AirProveError::Description(e)` | the description fails `validate` or `builder::decode` | As `e` (section 1.2). |
| `ProveError::Config` | `Config::validate` fails, or the seed rejects the public pieces or domain | No. |
| `ProveError::Shape` | a column has the wrong length, or the column count is wrong | No: not which column. |
| `ProveError::NonCanonical` | a base value is not below `p` | No: not the column or row. |
| `ProveError::Evaluator` | the evaluator returns `Err` (for an AIR: the public input buffer) | No. |
| `ProveError::Unsatisfied { round }` | the summand does not sum to the claim over the cube | Partly: the round, not the failing row or constraint (`air::check_rows` can find `(row, constraint)` but `prove` does not call it). |
| `ProveError::FinalCheck` | the final sumcheck value differs from the constraint value | No. |
| `ProveError::Transcript` | query sampler out of draws, or an internal opening step fails | No. |
| `ProveError::Guard`, `Rejected` | circuit guard or OOD sampler asks for a retry | Yes (retry). |
| `ProveError::Slot` | a multiproof does not fit its slot | No: not which slot nor the size needed. |
| `ProveError::Helpers` | building the C2 columns failed | No. |
| `TraceError::{Magic, Length, NonCanonical, TooLarge}` | trace file decoding | Partly. |
| `prove_air verify` | prints `rejected: {Error:?}`, e.g. `rejected: Parse` | No. |

### 1.4 Findings from the census

- **F1.** The description format admits a seed domain of up to 255 bytes (AIR-FORMAT.md section 3.3, `seed_len <= 255`) and `validate` accepts it, but the core's `semantic::seed` rejects a seed domain longer than 160 bytes with `Config`. A description with `161 <= seed_len <= 255` is valid and (if rule 14 holds) registrable, and every proof for it is rejected.
- **F2.** The core's pair walk over the C1 and C2 multiproofs requires the two slots to have equal length and returns `Parse` otherwise; neither `Config::validate` nor the description validator requires `slot_nodes[0] == slot_nodes[1]`. A description with different C1 and C2 capacities is valid and every proof for it is rejected.

## 2. Messages before and after

"Before" is what a developer sees today: the core's `Error` variant, printed by
`prove_air verify` as `rejected: <variant>`, or the validator's variant. "After" is this
crate's `stage`, `check` and `cause`. The causes are quoted from the tool's output; angle
brackets mark values that change from case to case.

### 2.1 Proofs

| Failure point | Before | After (stage / check: cause) |
|---|---|---|
| configuration invalid | `Config` | configuration / log-rows, domain-size, fold-arity, columns, openings, transcript-rows, ...: the failing `Config::validate` condition with its values |
| seed domain over 160 bytes | `Config` | configuration / seed-domain-length: the seed domain is longer than the 160 bytes the core accepts |
| truncated proof | `Parse` | parse / proof-truncated: the proof is truncated: expected N bytes for this configuration, got M |
| extended proof | `Parse` | parse / proof-extended: the proof is too long: expected N bytes for this configuration, got M (K extra) |
| length of another configuration | `Parse` | parse / proof-truncated or proof-extended: the proof was made for a different configuration: its length matches this circuit with 20 queries instead of 16 |
| magic or variant | `Parse` | parse / header-magic: the proof was made for a different circuit or its header was altered |
| reserved header byte | `Parse` | parse / header-reserved: the proof header was altered |
| non-canonical limb | `Parse` or `Semantic` | encoding / non-canonical-field-element (or sumcheck / round-coefficient-encoding, claims / claim-encoding, transcript / mask-sum-encoding): at the byte offset and field name, e.g. `semantic.round[3].c2` |
| semantic record header | `Semantic` | transcript / record-header: at the row and byte, with the expected tag and length |
| public input length, range, bit | `Semantic` | constraint-evaluation / public-input-length, public-input-range, public-input-bit: public input 0 is 2147483647, which is not a canonical M31 value |
| terminal relation, trace wrong | `Semantic` | terminal-relation: the prover's trace does not satisfy the constraints: the query positions in the proof match this transcript, ... |
| terminal relation, root changed | `Semantic` | terminal-relation: proof bytes were altered after proving: the C1 root in the semantic section does not authenticate the opened leaves at the prover's query positions |
| terminal relation, other | `Semantic` | terminal-relation: the Fiat-Shamir transcript differs from the prover's: the public input or the circuit differs from the ones the proof was made with, or a sumcheck round, mask sum or claimed value in the semantic section was altered |
| OOD sampler exhausted | `Transcript` | out-of-domain / ood-attempts |
| query sampler exhausted | `Transcript` | query-sampling / query-draws |
| geometry hint changed | `Query` | geometry / geometry-hint: proof bytes were altered after proving: geometry hint inv_fibre_y of query 5 was changed |
| transcript after the terminal check changed | `Query` | geometry / geometry-hint: the transcript after the semantic phase differs from the prover's: the geometry hints were made for fibre A but this transcript draws fibre B for query 0; ... (names the changed rows) |
| first fold | `Query` | first-fold: proof bytes were altered after proving: the opened values of query 7 (fibre F) do not fold to the folded value at that position, and the C1 Merkle root does not authenticate the opened leaves |
| final sumcheck certificate | `Relation` | final-relation (encoding / certificate-encoding for a non-canonical limb): at the certificate |
| final relation, folded tree | `Relation` | final-relation: the folded value at position P of query Q, tree folded |
| multiproof exhausted, duplicate, padding | `Parse` | merkle / multiproof-nodes, duplicate-opening, multiproof-padding: the tree, and for padding the byte offset |
| unequal C1/C2 slots | `Parse` | merkle / slot-capacity: the circuit declares C1 and C2 slot capacities 280 and 281; the verifier core requires them equal, so every proof for this circuit is rejected |
| Merkle root | `Merkle` | merkle / merkle-root: proof bytes were altered after proving: the C1 Merkle paths of the opened queries do not reach the committed root; ... |

### 2.2 Descriptions

| Rule | Before | After (examples from `tests/description_rules.rs`) |
|---|---|---|
| 1 | `Magic`, `Version`, `Reserved`, `TotalLen`, `Length`, `Truncated` | the byte and field, e.g. total_len says N bytes but the description has M bytes (truncated or extended after encoding) |
| 2 | `Shape`, `Protocol`, `PublicTypes`, `Constant`, `Poseidon`, `RowSet`, `LogUp`, `ProgramHeader`, `Operand` | the field and value, e.g. field `shape.openings[2]`, `constants[2]`, row set, table and entry indices |
| 3 | `Opcode`, `Truncated`, `Length` | instruction 0 has opcode 0x0d, which is not defined; the Program section ends after N instructions but n_instr is N+1 |
| 4 | `Register` | instruction K (ADD) reads register R, but the program has R registers; change: raise n_regs |
| 5 | `Register` | instruction K (ADD) writes register 1, which holds the constant 1 |
| 6 | `Undefined` | instruction K (ADD) reads register R before it is written |
| 7 | `Alias` | instruction K (DOTS) writes registers a..b which overlap its input registers c..d |
| 8 | `Index` | instruction K (LDPUB) reads public input 9; the circuit declares 3 public inputs |
| 9 | `Index` | instruction K is POS2 but the description has no Poseidon2 section |
| 10 | `EmitCount` | the program emits 0 constraints and 1 sum terms |
| 11 | `Degree` | sumcheck_degree D is below the static degree bound D+1; the constraint and instruction that reach it; change: set sumcheck_degree to D+1 |
| 12 | `Ceiling` | static compute ceiling N CU exceeds Solana's 1,400,000 per-transaction limit; the largest contributors are 16 x POS2 = ... CU, ... |
| 13 | `Counts` | the Protocol section declares helpers = 1 but the description has 2; change: set helpers to 2 |
| S1 to S5 | `ScopeShape`, `ScopeOutputs`, `ScopeChallenges`, `ScopeCopy`, `ScopeConditions` | which condition, e.g. instruction K (LOGUP) has k = 1; entries 3 and 1 (tag_delta 2) carry conditions (2, 0) and (1, 0) |
| 14 | `Security` | the configuration reaches 120 bits; the smallest change that clears 128 is 21 queries instead of 19 (133 bits; ...) |
