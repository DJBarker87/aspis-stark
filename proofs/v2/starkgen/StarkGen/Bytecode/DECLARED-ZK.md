# Declared payment mask and the payment's hiding theorem

## The payment's own hiding theorem

The payment's hiding results for its own verifier path are the V2 campaign
theorems in `proofs/v2/lean436/Priv/P14`. The general statement is

```lean
theorem campaignPrivacy {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2^28 * p)
    (hreal : RealWitnesses e family w actOf) :
    Close (real e family w t) (interact e family t start) (campaignBound n q k p)
```

in namespace `V2.ZK.Campaign.Seeded.Online.Wire.Joint` (`P14/Measure.lean`).
`Close p q ε` bounds the difference in acceptance probability of every
randomised Boolean test of the view by ε. The real experiment
`real e family w t` runs an adaptive client `t` that makes up to `r` oracle
queries and up to `n` payment requests. Each request is answered by the V2
seeded prover on the witness, in the V2 wire format, with one shared
classical random oracle. The client observes every oracle answer, every
serialised 65,372-byte proof or visible failure code, and what is
published. The simulator `interact` (`P12/Interface.lean`) answers oracle
queries lazily and produces each proof from `statement (family i)` alone.
`RealWitnesses` requires each witness to be a valid payment trace with
the real masked draws. The bound `campaignBound n q k p` is
n times the seed-expansion cost and stopped-sampler loss plus `badBound`
at q + 1369k + 2²⁸p queries. `ownerPrivacy130` and `ownerPrivacy`
(`P14/Owner.lean`) specialise to n = k = p = 2²⁰ and q = 2⁹⁶, with bounds
2⁻¹³⁰ and 2⁻¹²⁸. The theorem concerns the seeded prover in the random
oracle model, above the level of the algebraic message law under ideal
uniform masks. The real experiment fixes the V2 transcript, whose seed
uses binding byte 0 and the 2,037-byte public statement.

In `StarkGen` no hiding theorem mentions `paymentZk`. Its results for
`paymentZk` are soundness bounds (`payment_sound`, `payment_concrete`).
The `StarkGen.Zk.Prefix` hiding chain (`fixed_prefix`, `registered_simulation`,
`checked_masking`, `interval_masking`) assumes `d.masked = true`, the
prefix or interval writes and `verifierZk d`. The declared description
has `masked = false`, so none of these theorems apply to it.

## Weights of the compact declaration

`Declared.placement reg a` places power l of round i at the logical row of
coefficient `index a.positions 28 i l`. For records (4,2,8) and (60,2,2)
the coefficient is 16(Bᵢ + ⌊l/14⌋) + (l mod 14), with Bᵢ = 4 + 2i for i < 8
and Bᵢ = 44 + 2i for i ∈ {8, 9}. `declaredZk` puts Σᵢ Σₗ [position = r] xᵢˡ
at row r and puts boundary weight 1 at row r exactly when bit k of the
dictionary word for coefficient k is set, where k is the coefficient
whose logical row is r. `paymentZk` reads `maskSlot x (rowIdx (tau r))` and
gives boundary weight 0 on the active rows of the first row set, 1 elsewhere.

`DeclaredZk/Weights.lean` proves equality of the two tables.
Under tau = [3,4,2,0,1] coefficient k has logical row
16((⌊k/16⌋ mod 4) + 4(k mod 16)) + ⌊k/64⌋ (`logical_eq`), and tau sends a
logical row to the row numbered by its coefficient (`tau_row`). Hence the
declared position of coefficient k is row r exactly when paymentZk reads
coefficient k at r (`position_iff`). Round i, power l is declared at j
exactly when j mod 16 < 14, `maskCoord j = some i` and `maskPower j = l`
(`hit`). Both proofs use omega on digit arithmetic. The weight sum then
has at most one nonzero term, and it equals `maskSlot` (`compact_weight`).
For the boundary, `bitmap` checks by kernel decision that each of the
1,024 dictionary bits is the complement of membership of the logical row
in the payment row set; it evaluates only 16-bit words, list membership and
digit arithmetic. `compact_inactive` and `compact_zk` follow for every
proof of `Registered paymentV2`:

```lean
theorem compact_zk (reg : Registered paymentV2) :
    (declaredZk (placement reg compact) : ZkWeights cfg E K) = paymentZk
```

Consequently `airOf paymentV2 pub bit ξ D` and `relOf paymentV2 pub bit ξ D`
coincide under the two tables for every public input, geometry and field
pair (`compact_air`, `compact_relation`). Every AIR field, including the
terminal, the mask total, the mask claim weight, the boundary weights and
the query weights, is the same function. `compact_payment_bound` restates
`accepted_bound` for the compact declaration with `paymentZk`.

## Comparison of the two paths

In the model, the verifier functionals of the general path with the compact
declaration and of the payment's own weights are equal. The observer's
messages on the general path are produced by the payment prover
(`payment_attempt`) with the same base noise, balanced D, padded helpers,
salts, eight-attempt schedule and challenge guard (OWN-MASK.md lines
146–150 at `0fc426ba872`). For fixed challenges the messages are therefore
the same function of witness, mask and coins, by the Rust code and the
table equality. That Rust correspondence has no Lean proof.

The differences are in the transcript. `solmath-stark/src/semantic.rs:30`
(`seed`) hashes the seed domain, binding byte 1 followed by the 32-byte
AIR identifier, the public length and the 1,216-byte public projection,
where the V2 seed has binding byte 0 and the full statement (OWN-MASK.md
lines 153–155). The projection omits the request fields destination, fee
payout, delivery digest and expiry (OWN-MASK.md line 264). The AIR
identifier and the projection are functions of public data, so the
change re-encodes public inputs to the challenge oracle and adds no
witness-dependent value to the view. Proofs of one mode are rejected by
the other. The proof length is 65,372 bytes in both.

## Transport

The transport stops at the real experiment. `campaignPrivacy` is a
statement about `Wire.real`, whose challenge derivation is the V2 seed.
The general path's campaign is a different experiment: its oracle queries
on the seed domain have different inputs, the footprint set
`domain e family w t` changes, and the simulator would need to render the
general seed. No theorem identifies the general path's execution with
`Wire.real` up to this re-encoding, and the V2 bound is not proved for the
changed oracle inputs. At the algebraic level, with challenges fixed, the
starkgen development has no hiding theorem for `paymentZk` to transport;
`compact_zk` makes any such theorem transfer verbatim by rewriting, but
none exists. OWN-MASK.md lines 97–100 record that the payment's two
constrained helpers do not fit `StarkGen.Zk.fixedTape` directly.

Inspection finds nothing that an observer learns on the general path beyond the
payment path, other than the public AIR identifier in the seed. The
missing pieces are a Lean model of the general seed and the payment
prover's messages as functions of the AIR, a refinement of
`payment_attempt` with the bound seed to that model, and a re-run of the
V2 campaign argument with the general seed's oracle inputs. The seeded
sampler step belongs to the seeded-prover work.

## Evidence

Compiles ran on BUILD_HOST with the recipe of `bytecode-check.sh`: one
`lake env lean -j1 -M7000 -DElab.async=false` per file, `timeout 900`, in
its own scope with MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, and at
least 10 GiB available before each invocation. Objects whose recursive
source key matched another workspace's were copied into a fresh object
directory ([list](../../receipts/declzk-reused.tsv)); the others compiled
there ([runs](../../receipts/declzk-runs.tsv), columns as in the receipts
README). `#print axioms` output is in
[declzk-axioms.tsv](../../receipts/declzk-axioms.tsv); each of the eleven
results uses propext, Classical.choice and Quot.sound.

Of the 468 modules in the import closure of `DeclaredZk.Weights`, 244 were
copied and 224 compiled. The first attempt at `Bytecode.Registered` exited
1 because the copied objects lacked their `.olean.server` companions; after
copying all companion files the closure was rebuilt from that point. Three
edits of `Weights.lean` exited 1 on proof errors. All 231 invocations took
1052.27 s summed, peak 5,991,216 KiB, zero swaps, no timeouts; minimum
available memory before an invocation was 48,749,964 KiB. The final
`Weights.lean` (SHA-256 `6ccb9f44…`) exited 0 in 18.76 s with peak
5,985,360 KiB.
