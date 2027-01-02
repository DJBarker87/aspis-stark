# Author-declared masks

Fix a decoded description d after erasing the declaration and flag 32.
Keep LANES and RUNS, and use version 1 if neither remains. Keep the full
identifier of the original bytes for the transcript. For every registered,
scoped d, every assignment of a logical row to each round and exponent
0 through dR, and every Boolean boundary on the rows,
`registered_declared` bounds the probability of `IOP.Unexplained` by
2⁻¹²⁸. As in `registered_concrete`, fix the public values, bits, packing
element, scan and interactive prover before drawing a fresh ideal verifier
tape. The event is acceptance without a solution and a valid extracted
trace agreeing on the base columns.

At a fixed row and on a single coordinate slice, the mask weight is a
sum of constants and powers of the varying coordinate with exponents
at most dR. Repeated positions still give the same degree bound. The
boundary is constant. Neither rank nor disjointness is a premise.

## Registration

`Declared.accepted_bound` applies the result to both decoded suffix
formats. For each coefficient j the logical row is obtained by applying
tau to the base-four digits of j. The inverse permutation indexes the
boundary dictionary, so bit s in word groups[b] belongs to coefficient
16b+s. In a pair of width 2w, power l uses block start + stride t + ⌊l/w⌋
and slot l mod w. A table lists the indices in round-major order.

The following functions are in `crates/solmath-stark-air/src` at
`0fc426ba872`. The predicate `Declared.Accepted` works on complete decoded
records. It includes the following checks.

| Rust function | Check |
|---|---|
| `format::valid_v2_flags` | DECLARED excludes PREFIX, INTERVAL and ACTIVE_RUNS. The erased description retains the other flags. |
| `validate::validate_impl` | Shape, openings, tau permutation, protocol, public values, constants, Poseidon parameters, row sets, tables, registers, instructions, degree and counts. S11 excludes saturation. LDCOL and LDCOLS end before D. |
| `Air::check_declaration` | n ≤ 16, zk enabled, one C1 extension at the final column, 1–16 increasing u16 words, N/16 in-range group indices, every group used. |
| `Air::check_declaration`, pairs | Even width at most 32, positive counts totalling n, stride at least two, increasing disjoint block pairs within N/16. |
| `Air::check_declaration`, table | Exactly n(dR+1) strictly increasing indices below N. |
| `register::scope` | S1–S7 including mask placement, helper count, challenge schedule, copy table, provenance and link bounds. |
| `register::scope_lanes` | S8–S10 including clean lanes, the sum tail, and two distinct identity-loaded C2 helper columns. |
| `register::config_ok128` | Derived M31 configuration, well-formedness, side conditions and numeric upper bound. |

Rust also checks framing in `view`, the suffix minimum in
`Air::layout_length_ok`, and complete record lengths and kind in
`Air::check_declaration`. The decoded theorem requires neither a byte
parser premise nor the program's compute ceiling. Transferring the result
to the binary requires source refinement of decoding, the grouped
contraction and the verifier, including transcript binding.

## Frozen payment

`Payment.compact_registered` supplies `Declared.Accepted paymentV2 compact`.
The mask has 10 rounds of 28 powers, with records (4,2,8) and (60,2,2).
The dictionary has 12 words. Run `python3 compact_payment.py` to encode
the 100-byte suffix from the Lean constants, set flags to 38, update both
lengths in the frozen version 2 vector and check the SHA-256 against the
9,067-byte AIR in OWN-MASK.md.
