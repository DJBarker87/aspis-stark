# solmath-stark-gadgets

Gadget library and ready-made circuit templates for `solmath-stark-circuit` over the Mersenne-31 field `M = Z/(2^31 - 1)`, with Poseidon2-24 hashing matching `solmath-fields 0.1.0` bit for bit.

Every gadget is a plain Rust function that accepts `&mut Circuit`, an instance name, and input expressions or wires, allocates namespaced columns inside a scope, adds named constraints and witness rules, and returns its outputs. Values move between gadgets in two forms: row-wise gadgets (`basic`, `amount`) operate on `Val` over the row set named by `On`, while hashing and Merkle gadgets (`poseidon`, `merkle`) operate on `Wire` and share one 27-column `Poseidon2Unit` across the circuit so the verifier evaluates one `POS2` instruction for every hash.

## Ready-made templates (`templates`)

Each template in `src/templates/` compiles from a small config struct to a registered circuit bundled with a typed witness builder, a typed public-input struct, a `CostReport`, and `prove` / `verify` helpers, so a developer configures it without writing constraints. All four templates use distinct nonzero M31 domain separators: `DOMAIN_LEAF = 0x4d4c4541`, `DOMAIN_NODE = 0x4d4e4f44`, `DOMAIN_NULLIFIER = 0x4e554c4c`, `DOMAIN_COMMITMENT = 0x434f4d4d`, and `DOMAIN_PREIMAGE = 0x50524549`.

Each template config includes `masked: bool` (default `true`, enabling version-2 `FLAG_PREFIX` witness masking at 1,024 rows with two reserved unread C2 columns). Measured in release mode with LiteSVM 0.16.0 / Agave 4.2.1 on the production sBPF v3 verifier ELF (registration requires static verify ceiling at most `1,390,000 CU`):

| Template | Mode | Config | Rows | Committed cols | Verify ceiling (CU, static) | Proof (B) | Staging txs (create + 960 B writes) | Prove (s) | Register CU (LiteSVM) | Verify CU (LiteSVM CPI / verifier) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `allowlist` | unmasked | `depth = 20, secret_len = 10` | 1,024 | 29 | 895,309 | 59,664 | 64 (63 writes) | 3.98 | 315,538 | 833,670 / 830,247 |
| `allowlist` | **masked (default)** | `depth = 20, secret_len = 10` | 1,024 | 30 | 1,087,201 | 61,284 | 65 (64 writes) | 4.30 | 315,589 | 940,326 / 936,896 |
| `claim` | unmasked | `depth = 20, secret_len = 10, app_id = 1, bound_len = 9` | 1,024 | 30 | 941,421 | 61,284 | 65 (64 writes) | 4.30 | 375,238 | 880,909 / 877,440 |
| `claim` | **masked (default)** | `depth = 20, secret_len = 10, app_id = 1, bound_len = 9` | 1,024 | 32 | 1,156,038 | 64,524 | 69 (68 writes) | 5.08 | 379,105 | 1,011,508 / 1,008,025 |
| `preimage` | unmasked | `len = 10` | 256 | 29 | 733,440 | 51,836 | 55 (54 writes) | 1.84 | 149,524 | 687,970 / 684,586 |
| `preimage` | **masked (default)** | `len = 10` | 1,024 | 30 | 1,030,090 | 61,284 | 65 (64 writes) | 3.66 | 160,412 | 894,437 / 891,015 |
| `range_check` | unmasked | `bits = 30, blinding_len = 10` | 256 | 38 | 831,052 | 55,148 | 59 (58 writes) | 2.10 | 273,842 | 774,628 / 771,219 |
| `range_check` | **masked (default)** | `bits = 30, blinding_len = 10` | 1,024 | 39 | 1,139,085 | 64,920 | 69 (68 writes) | 4.57 | 282,429 | 997,200 / 993,752 |

All eight rows (unmasked and masked default configurations) fit within one Solana transaction (`verify_ceiling <= 1,390,000 CU`). Statements established by a verified proof:

* `allowlist`: knowledge of `secret` (`secret_len` M31 elements) and a depth-`depth` Merkle path whose leaf `hash(DOMAIN_LEAF, secret)` hashes with `compress(DOMAIN_NODE, ..)` to public `root`.
* `claim`: the `allowlist` statement for `secret` and public `root`, plus `public.nullifier == hash(DOMAIN_NULLIFIER, secret || [app_id])` for the same `secret`, with optional `public.bound` (`bound_len` M31 elements, e.g., a 32-byte recipient address encoded via `encode_bytes32`) hashed into the Fiat-Shamir transcript seed.
* `preimage`: knowledge of `preimage` (`len` M31 elements) with `hash(domain, preimage) == public.digest`.
* `range_check`: knowledge of integer `value` and `blinding` (`blinding_len` M31 elements) with `hash(domain, [value] || blinding) == public.commitment` and `0 <= public.min <= value <= public.max < 2^bits` as integers (`bits <= 30`, no modular wraparound).

## Gadgets

Column counts exclude the helper and mask columns added by `solmath-stark-circuit::compile`. Degrees are the polynomial degree of the constraint in the trace cells before any `On::Row` or `On::When` selector factor (a row selector adds 1 to the degree). For `Poseidon2Unit` gadgets, columns are 0 beyond the unit's 27 columns, and `POS2` fixes the sumcheck degree at 27.

| Gadget | What it constrains | Columns | Degree | Rows |
|---|---|---:|---:|---|
| `boolean(x)` | `x in {0, 1}` via `x (x - 1) = 0` | 0 | `2 deg(x)` | rows of `on` |
| `select(bit, a, b)` | `bit in {0, 1}`; returns expression `b + bit (a - b)` | 0 | 2 (bit); output `deg(bit) + max(deg a, deg b)` | rows of `on` |
| `is_zero(x)` | `x (1 - x * inv) = 0`; returns expression `1 - x * inv = [x = 0]` | 1 | `2 deg(x) + 1` (3 for degree-1 `x`) | rows of `on` |
| `is_equal(a, b)` | `is_zero(a - b)`; returns `[a = b]` | 1 | 3 (for degree-1 inputs) | rows of `on` |
| `conditional_equal(cond, a, b)` | `cond (a - b) = 0` (`cond != 0 -> a = b`) | 0 | `deg(cond) + max(deg a, deg b)` | rows of `on` |
| `range_check(x, bits)` | `0 <= x < 2^bits` (`1 <= bits <= 30`) by 4-bit digits | `ceil(bits / 4)` | `2^w` (16 for 4-bit digits; top digit `<= 16`) | rows of `on` |
| `range_check_with(x, bits, w)` | `0 <= x < 2^bits` (`1 <= bits <= 30`, `1 <= w <= 7`) by `w`-bit digits | `ceil(bits / w)` | `2^w` | rows of `on` |
| `less_than_unchecked(a, b, bits)` | `[a < b]` assuming `a, b < 2^bits` (`1 <= bits <= 29`) via `a - b + 2^bits = low + 2^bits * top` | `ceil(bits / 4) + 1` | 16 (digits), 2 (top), 1 (recomposition) | rows of `on` |
| `less_than(a, b, bits)` | range-checks `a` and `b` to `bits` bits, then `less_than_unchecked` | `3 ceil(bits / 4) + 1` | 16 | rows of `on` |
| `amount64(limbs)` | four 16-bit limbs on one row representing `sum_j 2^(16 j) a_j < 2^64` | 16 | 16 | rows of `on` |
| `add_no_overflow(a, b)` | `a + b < 2^64` for horizontal `Amount64` via three boolean carries and four 16-bit sum limbs | 19 | 16 | rows of `on` |
| `conserve(ins, outs)` | `sum(ins) = sum(outs)` as integers for horizontal `Amount64` (`M = max(len(ins), len(outs)) < 2^14`) | 3 | `2 M + 1` | rows of `on` |
| `amount_rows(v, first)` | four 16-bit limbs of `v` stored vertically on rows `first .. first + 4` | 4 | 16 (17 with selector) | 4 rows (`first .. first + 4`) |
| `conserve_rows(ins, outs, first)` | `sum(ins) = sum(outs)` for vertical 64-bit amounts on rows `first .. first + 4` | 1 | `2 M + 1` (`2 M + 2` with selector) | 4 rows (`first .. first + 4`) |
| `Poseidon2Unit::new` | allocates 24 state and 3 partial-round auxiliary columns and emits one `POS2` over all 16-row blocks | 27 | 27 (`POS2`) | all trace rows (`16` per block) |
| `poseidon2_permute(u, inputs)` | one width-24 Poseidon2 permutation matching `solmath_fields::poseidon2::permute` | 0 (uses unit) | `POS2` (27) | 16 rows (1 block) |
| `compress(u, domain, left, right)` | `permute(left \|\| right \|\| 0 \|\| 0 \|\| 0 \|\| domain)[0..10]` (`domain != 0`) | 0 (uses unit) | `POS2` (27) | 16 rows (1 block) |
| `hash(u, domain, inputs)` | rate-14 sponge matching `solmath_fields::poseidon2::hash`, returning 10-element digest (`domain != 0`) | 0 (uses unit) | `POS2` (27); absorption/holds degree 2 with selector | `16 * max(1, ceil(n / 14))` rows |
| `hash_state(u, domain, inputs)` | same sponge as `hash`, returning all 24 final state lanes | 0 (uses unit) | `POS2` (27) | `16 * max(1, ceil(n / 14))` rows |
| `merkle_path(u, leaf, path, depth, node)` | fixed-depth (`depth >= 1`) root from `leaf`, boolean index bits and siblings using `compress` | 0 (uses unit) | 3 (with selector); `POS2` (27) | `16 * depth` rows |
| `merkle_membership(u, root, leaf_data, path, depth, domains)` | `hash(leaf, leaf_data)` lies at `path` under public `root`, with distinct nonzero leaf and node domains | 0 (uses unit) | 3 (with selector); `POS2` (27) | `16 * (max(1, ceil(len / 14)) + depth)` rows |

## What lookup-based range checks would save in format v2

Version 1 of the AIR format (`AIR-FORMAT.md` section 5.1) restricts its single LogUp slot to copy links between fixed cells and provides no membership lookup into a table of values. Range checks therefore commit base-`2^w` digit columns and constrain each digit with a degree-`2^w` vanishing polynomial. With the default 4-bit digits, each concurrent 16-bit limb takes 4 committed base columns and each 30-bit value takes 8 committed base columns, both at constraint degree 16 (17 with a row selector).

Each committed base column increases the verifier ceiling (`crates/solmath-stark-circuit/src/ceiling.rs`) by `195 q + 100 q + 240 sets + 340 + 8 q` compute units, where `q` is the query count and `sets` is the total number of opening and out-of-domain claim sets. At `q = 18` and `sets = 3` (the 256-row transfer demo), one base column adds 6,514 CU to the verifier ceiling and 348 bytes to the proof; at `q = 21` and `sets = 6` (1,024-row payment parameters), one base column adds 8,143 CU and 456 bytes. Each degree-16 digit polynomial also adds about 2,500 CU to the interpreter static ceiling (10,000 CU per 16-bit limb, 20,000 CU per 30-bit value).

A version-2 format with LogUp membership lookups into a fixed table `0 .. 2^k` (for example an 8-bit table on any trace of at least 256 rows, a 10-bit table on a 1,024-row trace, or a 16-bit table on a 65,536-row trace) changes the range-check cost as follows.

| Workload | Format v1 (4-bit digits) | Format v2 (LogUp range lookup) | Saving |
|---|---|---|---|
| One horizontal 64-bit `amount64` (4 x 16-bit limbs) | 16 digit cols, deg 16 (~144,000 CU cols + interp at `q = 18`) | 8 byte cols at 256 rows, or 0 extra cols at `2^16` rows, deg 2–3 (plus 1 shared multiplicity col + 2 shared LogUp helpers) | 8–16 base cols, deg 16 -> 3 |
| Four horizontal 64-bit amounts (`2 in, 2 out`) | 64 digit cols (~417,000 CU in cols + ~160,000 CU interp at `q = 18`, 22.3 KB proof) | 32 byte cols at 256 rows (or 0 extra at `2^16` rows), 1 mult col, 2 LogUp helpers (~100,000 CU fixed) | ~268,000–477,000 CU, 11–22 KB proof, deg 16 -> 3 |
| Vertical 30-bit payment range check on 1,024 rows | 8 digit cols, deg 17 (~65,000 CU in cols + ~20,000 CU interp) | 3 ten-bit cols (or 1 vertical col across 12 rows) into a 1,024-row table, sharing the existing LogUp helper slot | 5–7 base cols (~55,000–75,000 CU), deg 17 -> 3 |

The fixed cost of a LogUp lookup table (two quintic helper columns and one multiplicity column, roughly 80,000–100,000 CU when the circuit does not already have copy links) breaks even around three concurrent 16-bit limbs (12 digit columns) and pays off substantially for horizontal 64-bit arithmetic or for circuits like the payment statement that already commit the LogUp helper columns.

## Examples

Run any example with `cargo run --release --example <name>`:

* Template examples (under 40 lines each): `template_allowlist` (24 lines), `template_claim` (31 lines), `template_preimage` (20 lines), `template_range_check` (27 lines).
* Custom gadget-composed examples:
  * `examples/allowlist.rs`: depth-20 Merkle allowlist membership (29 committed columns, static verify ceiling `938,123 CU`, estimated `861,197 CU`, proof `59,664` bytes, fits one transaction).
  * `examples/transfer.rs`: range-checked 64-bit transfer with two private inputs, one public output and one private change output using vertical `amount_rows` and `conserve_rows` (23 committed columns, static verify ceiling `677,483 CU`, estimated `621,930 CU`, proof `48,188` bytes, fits one transaction).
  * `examples/hash_chain.rs`: length-16 Poseidon2 hash chain between public start and end digests (29 committed columns, static verify ceiling `778,294 CU`, estimated `714,474 CU`, proof `51,836` bytes, fits one transaction).

## Payment sufficiency test

See [`PAYMENT-FROM-GADGETS.md`](PAYMENT-FROM-GADGETS.md) for the component-by-component reconstruction of the Aspis V2 payment statement (`aspis-stark-gadgets-payment-tests`, a test crate of the source repository not included here). With version-2 `LANES` and `FLAG_RUNS` enabled in `solmath-stark-circuit`, the gadget-built payment circuit compiles to 1,024 rows, 40 committed columns, static verify ceiling `1,214,627 CU` (below the `1,390,000 CU` registration cap), 65,324-byte proof, and measures `832,981 CU` register / `1,110,347 CU` CPI verify (`1,106,087 CU` verifier) in LiteSVM.
