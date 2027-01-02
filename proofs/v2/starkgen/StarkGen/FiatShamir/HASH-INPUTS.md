# Hash inputs for registered descriptions

## Verifier requests and the predecessor row

For a fixed registered description, the verifier receives the AIR
identifier from the account. The program hashes the description at
registration and hashes the public buffer for return data after success.
The requests below concern the proof check between those two calls.
Arbitrary earlier oracle reads retain their answers in the same history.
The prover's indexed salt enters the verifier as part of the leaf, and
the seeded hiding argument charges a hit on the secret seed.

In both payment descriptions, the second OOD draw on its first attempt
and the low component of the first sampled affine coefficient have the
same encoding for every 32-byte state s.

    candidate(s, 1, 0) = s ++ [1,1,0] = component(s, 1, 0)

The verifier calls both samplers in `verify.rs:159,184–185`. The two loops
in `transcript.rs:89–109,191–202` write the same three bytes after the
state. Neither domain nor the variant enters the suffix. In
[Stream.lean](Stream.lean), `exclusive_iff` proves that a predicate on
bytes can distinguish these two families for all states exactly when
there is at most one OOD point, given positive attempts and at least two
columns. With one point, the draw index at offset 33 is always zero
and the affine index is positive. With two or more points, both loops
use index 1 and final byte 0.

`no_payment_rule` allows the predicate to depend on the entire description.
The numeric premises are three points, 16 attempts and 27 + 2 + 1 columns
from `Bytecode/PaymentData.lean:7–8`, common to the two decodes in
`Bytecode/PaymentDecode.lean`. The [Rust test](stream.rs) registers both
vectors and runs the two samplers with SHA-256, starting the OOD sampler
at the zero state with a framed zero payload. Both runs give common
suffixes [1,1,0] and [1,2,0] and distinct states. See the
[measurements](stream-receipts.txt).

The distinction between a state argument and a computed state matters.
The claims absorption has 39 + 20m bytes for m quintic claims. The
opening absorption at row 30 has 38 + 20n bytes for n quintic OOD
evaluations. The lengths differ in parity. In
`equal_requires_equal_outputs` we prove that equal complete requests
after these two absorptions require equal hash outputs on distinct
inputs. In the two tests the absorptions measured 2,439 and 1,838 bytes.

The payment reduction assigns both requests the same kind of key.
In `lean436/P5/Grammar.lean:72–86,104–125`, `parse` records the request
and the state, and `position` uses the producer row to interpret the
suffix. In `lean436/P5/Reserve.lean:38–62`, `locate` follows producers in
the earlier history. For [1,1,0], the slot is OOD (1,0) at row 27 and
affine (0,0) at row 30. See `refine/CoinAddresses.lean::read_at`,
`FieldSlots.lean::affine_slot` and `StopSlots.lean::retry_slots` under
the ordered-state and uncontested-slot hypotheses. The opening versus
parent equality in [Domain.lean](Domain.lean) instead requires two
different keys, since only the opening has a transcript predecessor.

### Comparing the verifier formats

The following comparisons use a fixed description and the bound seed.

* Short requests occupy 33 to 37 bytes since there are one to four
  OOD points. Offset 32 separates draws from advances. Ordinary F
  draws and query blocks share [1], and ordinary advances share [2].
  G components share [1,j] across folds. The 35-byte draws share
  [1,i,j] exactly where the two index ranges intersect. The OOD
  advance has at least one counter after [2].
* Framed rows start at 38 bytes. Semantic lengths are odd and opening
  lengths even. Within each family offset 33 identifies the row.
  The parent length 66 would require a 28-byte opening payload, absent
  from the row table. A leaf has even length and starts with a tree
  tag distinct from the parent and the other leaves. A leaf matching
  a frame would have at least 32 fibre bytes. Fibre sizes are multiples
  of 16, and a 16-byte fibre gives 50 bytes, requiring a 12-byte opening
  payload absent from the table. Byte 33 would be the high byte of an M31
  word, below 128 by canonicality, whereas a row uses at least 160. The verifier checks
  the fibre words in `verify.rs:81–91`.
* The bound seed has at least 70 bytes. The opening initialisation has
  34 to 288 bytes. Compare each with rows and leaves of equal length,
  and compare the two initialisations if their lengths agree. Only the
  opening can also match a parent or a short request. For example,
  a one-byte opening domain gives 34 bytes, with the last two bytes
  free in the state, so it can match a G component. A 25-byte domain
  gives 58 bytes, distinct from the short requests, all row lengths,
  leaves, parent and bound seed. For both payments the bound seed has
  69 + 69 + 4 × 304 = 1,354 bytes, distinct from the other lengths.
  The 66-byte opening starts with 0x55 and the parent with 0x52.

## Prover salt and transcript advance

No registration rule that accepts the frozen payment can give a byte
parser distinct answers for every OOD advance and every indexed salt.

Both payment versions use three out-of-domain (OOD) points, 16 attempts
per point and 2²¹ leaves per tree. When the sampler accepts all three
points on the first try, the two formats give the same 36 bytes for
every 32-byte string s.

    advance(s, [0,0,0]) = s ++ [2,0,0,0] = s ++ le32(2) = salt(s, 2)

The verifier appends the successful counters in
`solmath-stark/src/transcript.rs:227–235`. The prover hashes each tree
seed and a little-endian index in `solmath-stark-prover/src/commit.rs:12–16,149–153`.
The explicit mode for the ordinary payment layouts accepts caller-supplied
salt seeds (`air.rs:494–504,569–572`). Neither format contains a domain
or variant field. Restricting the opening domain cannot affect this pair.

[SaltAdvance.lean](SaltAdvance.lean) defines `Exclusive` for just these
two families. For positive attempt counts and more than two leaves,
`exclusive_iff` proves that a separating predicate exists exactly when
the OOD count differs from three. The forward direction uses the equality
above and the reverse direction uses length. In `no_payment_rule`, the
registration predicate can inspect the entire description and the parser
can depend on the description. The three numeric premises come from
`Bytecode/PaymentData.lean:7–8` and the shared protocol section in
`Bytecode/PaymentDecode.lean:17–20`. The existing registration proofs are
`PaymentRegistered.lean:53–61`.

[salt_advance.rs](salt_advance.rs) registers each unmodified vector,
calls the real OOD sampler with a zero initial state and a correctly framed
zero claims payload, then passes the recorded absorbed digest to the salt
helper. Both functions use SHA-256. These are independent calls. The
format equality says nothing about the probability of equal prior digests
in an honest execution.

## Which parser law fails

In `proofs/v2/refine/ProducerKeys.lean:56–58`, `parse_advance` assigns
the advance to `.ask .copy 6 x d 0`. The payment proof uses that result
in `AdvanceClock.lean:68–75`. A second law classifying every salt outside
that class would contradict the first. The payment proof itself needs
only the advance law here. In the seeded model, `Bytecode/SeededKeys.lean:55–58`
encodes the indexed salt and `SeededCache.lean:14–16,63–65` excludes
36-byte inputs from the internal calls. The three-point advance falls
outside that length condition.

For the opening versus parent pair alone, reject precisely 33-byte opening
domains beginning with `52 02` in hex. The length follows from 66 − 33,
and the first two bytes are fixed by the parent prefix. [Domain.lean](Domain.lean)
gives the converse. The payment opening domain begins with `55`.

## Transcript inputs

Rust paths refer to the source revision in [the receipts](salt-receipts.txt).
Below, V denotes `crates/solmath-stark/src` and P denotes
`crates/solmath-stark-prover/src`. Concatenation joins the slices without
delimiters. Brackets contain individual bytes in decimal unless prefixed
by 0x. U(x) is a four-byte little-endian integer. States, roots, seeds,
salts and identifiers each occupy 32 bytes. An F element occupies five
little-endian M31 words and a G element two F elements, low part first.

Write n for log rows, b for log blowup, B for base columns, E₁ and E₂
for extension columns in C1 and C2, C = B + E₁ + E₂, k for the OOD count,
d for the semantic degree and z for the mask flag (0 or 1). There are
m = number of opening offsets + z claim sets and L = 2^(n+b−2) leaves.
The shape and protocol determine these counts, the order of the rows,
the row tags and the sampling limits. The author supplies the seed domain
D, opening domain O and variant v. The AIR identifier hashes the complete
description, including its magic and flags. Neither AIR format version
selects v. Both payment versions use v = 2.

| Request | Concatenated bytes | Length |
| --- | --- | ---: |
| AIR identifier | description | description length |
| Registered seed | D ++ [1] ++ AIR identifier ++ U(p) ++ public ++ C1 root | len(D) + 69 + p |
| Core seed without AIR binding | D ++ [0] ++ U(p) ++ public ++ C1 root | len(D) + 37 + p |
| Semantic row including claims | state ++ [0,160+r,t] ++ U(h) ++ payload | 39 + h |
| Opening initialisation | O ++ [v] ++ post-OOD state | len(O) + 33 |
| Opening row | state ++ [0,160+r] ++ U(h) ++ payload | 38 + h |
| Ordinary F or query block | state ++ [1] | 33 |
| Ordinary advance, including query blocks | state ++ [2] | 33 |
| G component | state ++ [1,j] for j = 0,1 | 34 |
| Affine component | state ++ [1,i,j] for 1 ≤ i < C and j = 0,1 | 35 |
| OOD candidate | absorbed state ++ [1,i,c] for 0 ≤ i < k and 0 ≤ c < attempt limit | 35 |
| OOD advance | absorbed state ++ [2] ++ k successful counters in point order | 33 + k |
| Verifier program return value digest | public | p |

Here p is the concatenated public byte length. For a valid AIR input it
equals four times the number of small values plus twenty times the number
of extension values. Both registered versions use the bound seed.
The core also supports the unbound seed for hand-written configurations.
The program hashes the description during registration and the public
bytes after successful verification (`programs/solmath-stark-verifier/src/lib.rs:94–97,172,193,237,281–284`).
The prover computes the AIR identifier in P/air.rs:521 and again for
PREFIX in P/prefix.rs:226. See V/semantic.rs:29–65,191–218 and
V/transcript.rs:19–235 for the hash calls. The query sampler reads eight
little-endian u32 candidates per block and advances after hashing each
block. It keeps the first occurrence of each masked index. OOD candidates
and affine components can share suffixes. The payment parser uses the
predecessor row to identify the slot (`lean436/P5/Grammar.lean:104–120`).

### Row payloads

Let a and e be the pre-C2 and post-C2 challenge counts, and f = a + e + z.
The row number is r, the semantic record tag is t and h counts payload
bytes only. The row formats follow V/layout.rs:45–81,111–129,
V/verify.rs:154–190,217–224, V/fold.rs:16–17,433 and
P/prove.rs:255–345,362–401,478–499.

| Row | t | Payload | h |
| --- | --- | --- | ---: |
| Semantic 0 ≤ r < f except the next two cases | 0 | empty | 0 |
| Semantic a | 1 | C2 root | 32 |
| Semantic f−1 when z = 1 | 2 | mask sum | 20 |
| Semantic f through f+n−1 | 2 | coefficients 0,2,…,d in F | 20d |
| Semantic f+n | 3 | claims in set order, then column order | 20mC |
| Opening 30 | | OOD evaluations in point order, then column order | 20kC |
| Opening 31 | | boundary in G if z = 1, empty otherwise | 40z |
| Opening 32 | | first fold coefficients 0,1,2,3,5,6 in G | 240 |
| Opening 33 | | folded root then second fold coefficients in the same order | 272 |
| Opening 34 | | final vector in G | 40 × 2^(n−4) |
| Opening 35 | | empty | 0 |
| Opening 49 | | second fold claim then second residual right side in G | 80 |
| Opening 50 through 50+n−5 | | final round coefficients 0,2 in G | 80 |

Semantic rows before the claims row draw F. The claims row starts the
OOD sampler. Opening rows 30, 32–33 and 34 use the affine, G and query
samplers respectively. The other opening rows draw F. A 25-byte O gives
a 58-byte initialisation. Three OOD counters give a 36-byte advance.
Both calls occur in the same transcript when both conditions hold.

## Commitments and prover randomness

The tree tag T is 0x71 for C1, 0xf1 for C2 and 0x72 for the folded tree.
Each fibre lists four points, then the lanes within each point. C1 lists
base lanes before extension lanes. The folded tree uses L/4 active leaves
and 3L/4 separately salted zero payloads. The prover repeats salt requests
when writing openings. See V/merkle.rs:11–50,116–131,
P/commit.rs:7–26,98–155,185–228 and P/prove.rs:424–429.

| Request | Concatenated bytes | Length |
| --- | --- | ---: |
| C1 leaf | [0x10,0x71] ++ fibre ++ salt | 34 + 16B + 80E₁ |
| C2 leaf | [0x10,0xf1] ++ fibre ++ salt | 34 + 80E₂ |
| Folded leaf | [0x10,0x72] ++ four G values or 160 zero bytes ++ salt | 194 |
| Parent at any level | [0x52,2] ++ left ++ right | 66 |
| Tree seed | ASCII `ASPIS-STARK:PROVER:LEAF-SALTS` ++ seed ++ [T] | 62 |
| Leaf salt | tree seed ++ U(index), 0 ≤ index < L | 36 |
| Ordinary mask seed | ASCII `ASPIS-STARK:PROVER:MASK-SEED` ++ seed | 60 |
| Ordinary mask draw | ASCII `ASPIS-STARK:PROVER:MASK-COLUMN` ++ mask seed ++ U(row) ++ [counter] | 67 |
| PREFIX draw | ASCII `ASPIS-STARK:PREFIX:2` ++ seed ++ [column] ++ U(row) ++ [counter] | 58 |
| Optional retry k′ > 0 | retry domain ++ master ++ [k′] | len(retry domain) + 33 |

The optional retry wrapper takes the domain from its caller. Attempt zero
uses the master directly. Ordinary mask draws wrap the counter after 255.
PREFIX draws stop after 256 attempts. The generic AIR prover rejects
declared layouts before the randomness dispatch. See P/prove.rs:65–85,113–118,
P/mask.rs:35–55, P/prefix.rs:13–25 and P/air.rs:542–588.
