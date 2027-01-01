# A soundness model parametrised by the circuit configuration

This directory restates the V2 mathematical soundness argument of `proofs/v2/lean436` for an arbitrary configuration of the Circle STARK: number of sumcheck variables, round degree, list size, columns, constraint lanes, helper sums, copy links, opening points, out-of-domain points, code sizes, queries and final rounds. The soundness statement is that an accepted proof yields a trace satisfying the AIR except with probability `ErrorBound cfg`. Zero knowledge is a separate property and is not treated here. The existing V2 modules are imported unchanged; each parametric theorem is instantiated at the V2 configuration, and the instantiation is checked against the compiled V2 theorem by an equality of types proved by `rfl`.


## Configuration and error bound

[Config.lean](StarkGen/Config.lean) defines `StarkGen.Config` (the sizes of the census table and the three atoms `a ≥ 1/|E|`, `b ≥ 1/|K|`, `c ≥ 1/(|E| − |m|)`), the well-formedness conditions `Config.WF` and

    ErrorBound cfg = Σ_{i ∈ tests} cfg.rowCost i,

with the fifteen charges in transcript order:

| Stage | Charge |
|---|---|
| copy | `L · ((links·dLink + 4·links) · a)²` |
| θ | `(lanes − 1) · L · a` |
| equality | `n · L · a` |
| μ | `helpers · L · a` |
| η | `L · a` |
| masked rounds | `n · dR · L · a` |
| out-of-domain | `C(L,2) · (dO · c)^k` |
| affine batch | `((cols − 1) · K₀ + 2L) · b` |
| κ | `(openings + k) · L · a` |
| first fold | `(K₁ + dF · L) · b` |
| second fold | `(K₂ + dF · L) · b` |
| queries | `C(T₁ − 1, q) / C(N₁, q)` |
| residuals | `2 (q − 1) · a` |
| final batch | `a` |
| final rounds | `2 f · a` |

`Config.WF` requires nonnegative atoms, `dO = 2^n`, four-to-one folds (`N₀ = 4N₁`, `N₁ = 4N₂`, `dO = 4(d₁+1)`, `d₁+1 = 4(d₂+1)`), the thresholds `4T₂ ≤ T₁` and `T₀ ≤ 4T₁`, and for each code the side conditions under which the ArkLib proof of BCH+25 Theorem 4.6 in `lean-arklib/BCH/Bridge.lean` bounds the exceptional set by its cap: `1 ≤ d`, `d ≤ N − 2`, `121·d·N ≤ 100·T²` and `1331·D·N² ≤ 3·d·K` (curve degree `D = 1` for the circle code and `3` for the folds).

`StarkGen.v2` is the V2 configuration (`n = 10`, `dR = 27`, `L = 469`, `cols = 30`, `lanes = 33`, `helpers = 4`, `links = 133`, `dLink = 24`, `openings = 4`, `k = 3`, `dO = 1024`, codes of 2^23, 2^21 and 2^19 points with degrees 1024, 255, 63 and thresholds 101,951, 25,488, 6,372, caps `k0 k1 k2`, `dF = 6`, `q = 21`, `f = 6`, atoms `atom`, `atom²`, `accepted`).

* `StarkGen.v2_rowCost (i : Test) : v2.rowCost i = cost i`
* `StarkGen.v2_errorBound : ErrorBound v2 = R`
* `StarkGen.v2_errorBound_lt : ErrorBound v2 < unit133`

The query charge is compared with `H` by rewriting `25488 − 1 = 25487`; no binomial coefficient is evaluated. Statement class: definitions and arithmetic identities.

`StarkGen.v2` is the configuration of the `lean436` V2 model, whose copy graph has 133 links (the original payment layout of `lean436/P6/Parameters.lean`). The current Rust verifier checks 139 links, the split-key layout of `nkmodel/Base.lean`. Every V2 corollary in this directory reproduces the 133-link model. The 139-link circuit is a separate instance, `StarkGen.nk`. Its proved copy charge (`copyCostNK`, degree 3346) is below the 133-link charge used here (degree 3724), so no V2 bound understates the current circuit. The derivation is under "Copy-link count" below.

## Layer 1. Masked sumcheck rounds and the terminal evaluation

[Sumcheck.lean](StarkGen/Sumcheck.lean), model theorems, no hypotheses beyond those displayed.

```lean
theorem StarkGen.masked_rounds [Nonempty Ω] [Fintype I] {n d L : ℕ} (past : Fin n → Ω → I)
    (draw : Fin n → Ω → K) {a : ℚ} (ha : 0 ≤ a) (law : ∀ r, Fresh (past r) (draw r) a)
    (sent : Fin n → I → K[X]) (truth : Fin n → Fin L → I → K[X])
    (deg : ∀ r j i, (sent r i - truth r j i).natDegree ≤ d)
    (E : Finset Ω) (hit : ∀ w ∈ E, ∃ r j, let f := sent r (past r w) - truth r j (past r w)
      f.eval 0 + f.eval 1 ≠ 0 ∧ f.eval (draw r w) = 0) :
    prob E ≤ n * d * L * a

theorem StarkGen.wrong_claim [Nonempty Ω] [Fintype I] {n d L l : ℕ} (cap : l ≤ L) (past) (draw)
    {a} (ha : 0 ≤ a) (law) (sent : Fin n → I → K[X]) (truth : Fin n → Fin l → I → K[X])
    (ds : ∀ r i, (sent r i).natDegree ≤ d) (dt : ∀ r j i, (truth r j i).natDegree ≤ d) (E)
    (hit : ∀ w ∈ E, ∃ r j claim, u(0)+u(1) = claim ∧ v(0)+v(1) ≠ claim ∧ u(draw) = v(draw)) :
    prob E ≤ n * d * L * a

structure StarkGen.Rounds (K) [Field K] (n L d : ℕ)   -- sent, truth : .. {f // natDegree ≤ d}
theorem StarkGen.rounds_bound [Fintype K] (t : Rounds K n L d) {a} (ha : 0 ≤ a)
    (h : 1 / |K| ≤ a) : prob (event (wrong t)) ≤ n * d * L * a
theorem StarkGen.masked_charge [Fintype K] (cfg : Config) (t : Rounds K cfg.n cfg.L cfg.dR)
    (ha : 0 ≤ cfg.a) (h : 1 / |K| ≤ cfg.a) : prob (event (wrong t)) ≤ cfg.rowCost .masked
theorem StarkGen.equality_charge [Fintype A] [Nonempty A] [Fintype K] (cfg : Config) (z : A → K)
    (inj : Injective z) (ha : 0 ≤ cfg.a) (h : 1 / |A| ≤ cfg.a) (t : Sequence A K cfg.n cfg.L 1) :
    prob (event (erased z t)) ≤ cfg.rowCost .equality
theorem StarkGen.locate (t : Rounds K (n+1) L d) (w) (bad : falseSum t w) : wrong t w
theorem StarkGen.masked_total {s : Rounds K (n+1) L d} {r} {j : Fin L} {x y z : K}
    (safe : ¬ falseSum s r) (sent : Chain (sent rows) r x z) (truth : Chain (true rows j) r y z) : y = x
theorem StarkGen.uncontract [Fintype K] {r : Fin n → K} {f : (Fin n → Bool) → K}
    {s : Sequence K K n L 1} (safe : ¬ erased id s r)
    (test : ∀ i, ChecksRow (s i (prefixAt i r)) (erasePoly r f i))
    (hz : contract r f n (fun _ => false) = 0) : ∀ i, f i = 0
```

`masked_total` identifies the prover's initial masked sum with the true total whenever the two chains end at the same terminal value, the value of the AIR's terminal function at the random point; `uncontract` inverts the `n` equality tests and recovers the vanishing of the θ-batched row table on all `2^n` Boolean rows.

V2 instantiation, [V2Sumcheck.lean](StarkGen/V2Sumcheck.lean). Each theorem is stated with the V2 statement and proved from the parametric one; `example : type_of% @V2.Sound.X = type_of% @StarkGen.V2.X := rfl` checks the statement against the compiled V2 module.

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| `masked_rounds` at `n = 10`, `d = 27` | `StarkGen.V2.masked_rounds` | `V2.Sound.masked_rounds` |
| `wrong_claim` at `n = 10`, `d = 27`, `L = 469` | `StarkGen.V2.wrong_claim` | `V2.Sound.wrong_claim` |
| `rounds_bound` via `ofV2 : V2.Sound.Rounds K → Rounds K 10 469 27` | `StarkGen.V2.rounds_bound` | `V2.Sound.rounds_bound` |
| `locate` at `n+1 = 10` | `StarkGen.V2.locate` | `V2.Sound.locate` |
| `masked_total` at `n+1 = 10` | `StarkGen.V2.masked_total` | `V2.Sound.IOP.masked_total` |
| `uncontract` with `contract_eq`, `erasePoly_eq` | `StarkGen.V2.uncontract` | `V2.Sound.IOP.uncontract` |
| `masked_charge cfg := v2` | `StarkGen.V2.masked_charge : .. ≤ cost .masked` | (row cost of `Sound/Charges.lean`) |

Hypotheses retained: the displayed ones only. The composition of these steps with the θ, μ and η cancellations into `IOP.constraints` goes through the payment-shaped `Air` interface (obstruction O3 of the census) and is not restated in this layer.

## Layer 2. Claim batching

[Batching.lean](StarkGen/Batching.lean), model theorems.

```lean
theorem StarkGen.theta_charge [Field E] [Fintype E] (cfg : Config) (t : Polys E cfg.L (cfg.lanes - 1))
    (ha : 0 ≤ cfg.a) (h : 1 / |E| ≤ cfg.a) : prob (event (cancel t)) ≤ cfg.rowCost .theta
theorem StarkGen.mu_charge  .. (t : Polys E cfg.L cfg.helpers) .. : prob (event (cancel t)) ≤ cfg.rowCost .mu
theorem StarkGen.eta_charge .. (t : Polys E cfg.L 1) .. : prob (event (cancel t)) ≤ cfg.rowCost .eta
theorem StarkGen.kappa_charge [Fintype E] [Field K] (cfg) (t : Polys K cfg.L cfg.claims) (z : E → K)
    (inj : Injective z) (ha) (h : 1 / |E| ≤ cfg.a) : prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .kappa

def StarkGen.Prox (K) [Field K] [Fintype K] (n d T D cap : ℕ) : Prop :=
  ∀ {I} [Fintype I], Fintype.card I = n → ∀ x : I → K, Injective x →
    ∀ u : Fin (D+1) → I → K, ({z | ¬ lifts x d T u z} : Finset K).card ≤ cap
theorem StarkGen.prox_of_row (bch : BCH25_Theorem_4_6 K) (order : Nat.card K = (2^31-1)^10)
    (row : Row n d T D cap) : Prox K n d T D cap
theorem StarkGen.correlated [Fintype Ω] [Fintype I] [Nonempty Ω] (prox : Prox K n d T D cap)
    (length : Fintype.card I = n) (x : I → K) (inj) {P} [Fintype P] {past : Ω → P} {z : Ω → K} {b}
    (hb : 0 ≤ b) (law : Fresh past z b) (words : P → Fin (D+1) → I → K) :
    prob {w | ¬ lifts x d T (words (past w)) (z w)} ≤ cap * b

structure StarkGen.Batch (K) [Field K] (m L : ℕ) (I)   -- line : ∀ i : Fin m, Other K i → Fin 2 → I → K,
                                                     -- checks : Fin 2 × Fin L → Direction K m
theorem StarkGen.batch_bound [Fintype K] [Fintype I] (prox : Prox K n dO T 1 cap)
    (card : Fintype.card I = n) (x : I → K) (inj) (t : Batch K m L I) {b} (hb : 0 ≤ b)
    (h : 1 / |K| ≤ b) :
    prob (event fun w => exceptional x dO T t w ∨ projected t w) ≤ (m * cap + 2 * L) * b
theorem StarkGen.affine_charge [Fintype K] [Fintype I] (cfg : Config)
    (prox : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (card : Fintype.card I = cfg.N₀) (x) (inj)
    (t : Batch K (cfg.cols - 1) cfg.L I) (hb : 0 ≤ cfg.b) (h : 1 / |K| ≤ cfg.b) :
    prob (event fun w => exceptional x cfg.dO cfg.T₀ t w ∨ projected t w) ≤ cfg.rowCost .affineBatch
theorem StarkGen.affine (x : I → K) (A : Finset I) (ha : T ≤ A.card) (W) (U : Fin m → I → K)
    (g : Fin m → K) (batch) (eq : ∀ i, batch i = W i + ∑ j, g j * U j i) (line : Fin m → Fin 2 → I → K)
    (dir : ∀ j, line j 1 = U j) (at_g : ∀ j, mix (line j) (g j) = batch)
    (good : ∀ j, lifts x dO T (line j) (g j)) (hb : fits x dO A batch) :
    fits x dO A W ∧ ∀ j, fits x dO A (U j)
```

Hypotheses retained: `Prox` for the circle code, which is BCH+25 Theorem 4.6 (ArkLib) for one Reed–Solomon code, stated without a field-order premise. This removes obstruction O1 from the statements: V2's proposition `BCH25_Theorem_4_6 K`, with its fixed row table and field order, is used only in `prox_of_row`. `Prox` for any code satisfying the side conditions of `Config.WF` is derived from ArkLib in layer 4 (`StarkGen.prox_of_johnson`).

V2 instantiation, [V2Batching.lean](StarkGen/V2Batching.lean):

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| `correlated` with `prox_of_row` | `StarkGen.V2.correlated` | `V2.Sound.correlated` |
| `affine` at `m = 29`, `dO = 1024`, `T = 101951` | `StarkGen.V2.affine` | `V2.Sound.affine` |
| `affine_charge v2` with `batchOfV2 : V2.Sound.Batch K → Batch K 29 469 Circle`, `prox_of_row .. Row.circle` and `v2_rowCost` | `StarkGen.V2.batch_bound` | `V2.Sound.batch_bound` |

The θ, μ, η and κ charges have no standalone V2 theorem (they are cases of `V2.Sound.local_bound`); at the V2 configuration their right-hand sides are `cost .theta`, `cost .mu`, `cost .eta`, `cost .kappa` by `v2_rowCost`.

## Layer 3. Out-of-domain sampling

[OOD.lean](StarkGen/OOD.lean), model theorems.

```lean
theorem StarkGen.simultaneous {k d : ℕ} (list : Finset (J → K[X])) (deg : ∀ u ∈ list, ∀ j, (u j).natDegree ≤ d)
    (S : Fin k → Ω → Option K) {c} (hc : 0 ≤ c)
    (joint : ∀ x : Fin k → K, prob {w | ∀ i, S i w = some (x i)} ≤ c^k)
    (E) (hit : ∀ w ∈ E, ∃ u ∈ list, ∃ v ∈ list, u ≠ v ∧
      ∃ x : Fin k → K, (∀ i, S i w = some (x i)) ∧ ∀ i, agree u v (x i)) :
    prob E ≤ list.card.choose 2 * (d * c)^k
theorem StarkGen.ood_bound {k L dO} (list) (cap : list.card ≤ L) (deg : .. ≤ dO) (S) (hc) (joint) (E) (hit) :
    prob E ≤ L.choose 2 * (dO * c)^k
structure StarkGen.Candidates (K) [Field K] (cols L dO : ℕ)   -- list : Finset (Fin cols → K[X]), cap, deg
theorem StarkGen.points_bound [Fintype A] [Nonempty A] (t : Candidates K cols L dO) (z : A → K)
    (inj : Injective z) {c} (hc : 0 ≤ c) (h : 1 / |A| ≤ c) :
    prob (event (ambiguous (k := k) t z)) ≤ L.choose 2 * (dO * c)^k      -- coins : Fin k → A
theorem StarkGen.ood_charge [Fintype A] [Nonempty A] (cfg : Config) (t : Candidates K cfg.cols cfg.L cfg.dO)
    (z : A → K) (inj) (hc : 0 ≤ cfg.c) (h : 1 / |A| ≤ cfg.c) :
    prob (event (ambiguous (k := cfg.k) t z)) ≤ cfg.rowCost .ood
theorem StarkGen.candidates [Fintype I] {T} (x : I → K) (inj) (W : I → Fin cols → K) (hd : dO ≤ T)
    (strict : |I| * dO < T^2) (cap : |I| * (T - dO) / (T^2 - |I| * dO) ≤ L) :
    ∃ t : Candidates K cols L dO, ↑t.list = matching x W dO T
theorem StarkGen.circle_candidates [Fintype I] {cfg : Config} (wf : cfg.WF) (card : |I| = cfg.N₀)
    (x : I → K) (inj) (W : I → Fin cfg.cols → K) :
    ∃ t : Candidates K cfg.cols cfg.L cfg.dO, ↑t.list = matching x W cfg.dO cfg.T₀
```

`simultaneous` takes a joint atom `c^k` for the `k` draws in place of the V2 premises of three marginal atoms and a product law; the V2 premises imply it. Hypotheses retained: the displayed ones; `circle_candidates` uses `Config.WF.list₀` (Johnson list bound at most `L`). [Config.lean](StarkGen/Config.lean) now also proves `StarkGen.v2_wf : v2.WF`; every condition is a comparison of naturals below 2^70 closed by `norm_num`.

V2 instantiation, [V2OOD.lean](StarkGen/V2OOD.lean):

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| `simultaneous` at `k = 3` with `S = ![X, Y, Z]` | `StarkGen.V2.simultaneous` | `V2.Sound.simultaneous` |
| the corollary above with `C(469,2) = 109746` (`pair_count`) | `StarkGen.V2.ood469` | `V2.Sound.ood469` |
| `points_bound` at `k = 3` with `candOfV2` and `transport` along `tripleEquiv : (Fin 3 → A) ≃ Triple A` | `StarkGen.V2.triple_bound` | `V2.Sound.triple_bound` |
| `circle_candidates v2_wf` | `StarkGen.V2.circle_candidates` | `V2.Sound.circle_candidates` |
| `ood_charge v2` | `StarkGen.V2.ood_charge : .. ≤ cost .ood` | (row cost) |

## Layer 4. Queries, folds and the proximity premise

[ProxProof.lean](StarkGen/ProxProof.lean), model theorems. The proof is ArkLib's Johnson curve exact power agreement theorem (`exists_johnson_curve_exactPowerAgreement_of_fintype`, `johnsonSuccExceptionCount_lt_closed`), that is BCH+25 Theorem 4.6 (ECCC TR25-169, pp. 28–29) as formalised in ArkLib, following `lean-arklib/BCH/Bridge.lean` with its three-row table `row_params` replaced by the four side conditions and without a field-order premise. ArkLib and CompPoly are compiled from the vendored sources in `bchlink/vendor` (181 files, see the receipts).

```lean
theorem StarkGen.prox_of_johnson (K) [Field K] [Fintype K] {n d T D cap : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n - 2) (hquad : 121 * d * n ≤ 100 * T ^ 2)
    (hcap3 : 1331 * D * n ^ 2 ≤ 3 * d * cap) : Prox K n d T D cap
theorem StarkGen.prox_circle (K) [Field K] [Fintype K] {cfg : Config} (wf : cfg.WF) :
    Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀            -- likewise prox_first (N₁ d₁ T₁ 3 K₁), prox_second
theorem StarkGen.v2_bch (K) [Field K] [Fintype K] : BCH25_Theorem_4_6 K
```

`v2_bch` is V2's proximity proposition for every finite field, derived from `prox_of_johnson` and `v2_wf`; it carries no field-order premise.

[Folds.lean](StarkGen/Folds.lean), model theorems. The fold arity four is structural: the first line is `I₂ × Fin 4` and the circle domain `(I₂ × Fin 4) × Fin 4` for an arbitrary finite type `I₂`.

```lean
theorem StarkGen.sampling {S : Finset I} {q N T} (hs : S.card ≤ T) (qs : Ω → Finset I)
    (law : ∀ t, t.card = q → prob {w | qs w = t} ≤ 1 / C(N,q)) (E)
    (hit : ∀ w ∈ E, qs w ⊆ S ∧ (qs w).card = q) : prob E ≤ C(T,q) / C(N,q)
theorem StarkGen.scan [Nonempty Ω] [Fintype P] [DecidableEq I] {q N T} (past : Ω → P) (S : P → Finset I)
    (qs : Ω → Finset I) (law : ∀ i t, t.card = q → prob {w | past w = i ∧ qs w = t} ≤ prob {w | past w = i} / C(N,q))
    (E) (hit : ∀ w ∈ E, (S (past w)).card ≤ T ∧ qs w ⊆ S (past w) ∧ (qs w).card = q) :
    prob E ≤ C(T,q) / C(N,q)
theorem StarkGen.sample_bound [Fintype I] {q N T} (length : |I| = N) (S : Finset I) :
    prob (event fun w : powersetCard q univ => S.card ≤ T ∧ w.val ⊆ S) ≤ C(T,q) / C(N,q)
theorem StarkGen.query_charge [Fintype I] (cfg) (length : |I| = cfg.N₁) (S) :
    prob (event fun w => S.card ≤ cfg.T₁ - 1 ∧ w.val ⊆ S) ≤ cfg.rowCost .queries
theorem StarkGen.queryCharge_le (cfg) (h₁ : cfg.T₁ - 1 ≤ cfg.N₁) (h₂ : cfg.q ≤ cfg.T₁ - 1) (h₃ : 0 < cfg.N₁) :
    cfg.queryCharge ≤ ((cfg.T₁ - 1) / cfg.N₁)^cfg.q
structure StarkGen.Fold (I K) [Field K] (L dF : ℕ)     -- channels : Fin 4 → I → K, discrepancy : Polys K L dF
theorem StarkGen.fold_bound [Fintype K] [Fintype I] (prox : Prox K n d T 3 cap) (len : |I| = n) (x) (inj)
    (t : Fold I K L dF) {b} (hb : 0 ≤ b) (h : 1 / |K| ≤ b) :
    prob (event fun w => ¬ lifts x d T t.channels w ∨ cancel t.discrepancy w) ≤ (cap + dF * L) * b
theorem StarkGen.fold₀_charge / fold₁_charge (cfg) (prox) (len : |I| = cfg.N₁ / cfg.N₂) .. ≤ cfg.rowCost .fold₀ / .fold₁
theorem StarkGen.backwards (hT : 4 * T₂ ≤ T₁) (hT₀ : T₀ ≤ 4 * T₁) (x₁ x₂ u v α β V f) (hf : f.natDegree ≤ d₂)
    (S) (hs : T₁ ≤ S.card) (test₁) (test₂) (good₁ : lifts x₁ d₁ T₁ u α) (good₂ : lifts x₂ d₂ T₂ v β)
    (reassemble) (x₀ batch) (circle) : T₀ ≤ (S ×ˢ univ).card ∧ fits x₀ dO (S ×ˢ univ) batch
theorem StarkGen.lift_cost (p₀ : Prox K N₀ dO T₀ 1 K₀) (p₁ : Prox K N₁ d₁ T₁ 3 K₁) (p₂ : Prox K N₂ d₂ T₂ 3 K₂)
    (len len₁ len₂) (x₀ x₁ x₂) (i₀ i₁ i₂) (hb) (past : Fin m → Ω → P) (s t) (g α β) (h h₁ h₂ : Fresh ..) (line u v) :
    prob (lifting failures) ≤ m * (K₀ * b) + (K₁ * b + K₂ * b)
theorem StarkGen.proximity (p₀ p₁ p₂) (hT hT₀) (len len₁ len₂) .. (law) (eq dir at_g reassemble circle)
    (E) (sampled hf test₁ test₂) (failure : ∀ w ∈ E, ¬ joint x₀ T₀ dO (S (r w)) (W w) (U w)) :
    prob E ≤ C(T₁ - 1, q) / C(N₁, q) + (m * (K₀ * b) + (K₁ * b + K₂ * b))
```

Hypotheses retained: the displayed ones. The reassembly of a fold from its four channels (`reassemble`, `circle`) is an explicit algebraic hypothesis, as in V2.

V2 instantiation, [V2Folds.lean](StarkGen/V2Folds.lean):

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| `sampling` at `q = 21`, `N = 2^21`, `T = 25487` | `StarkGen.V2.sampling` | `V2.Sound.sampling` |
| `backwards` at `d₁ = 255`, `d₂ = 63`, `T₀ = 101951`, `T₁ = 25488`, `T₂ = 6372` | `StarkGen.V2.backwards` | `V2.Sound.backwards` |
| `lift_cost` with `prox_of_row` on the three rows, `m = 29` | `StarkGen.V2.lift_cost` | `V2.Sound.lift_cost` |
| `sample_bound` | `StarkGen.V2.sample_bound` | `V2.Sound.sample_bound` |
| `fold_bound` with `foldOfV2 : V2.Sound.Fold I K → Fold I K 469 6` | `StarkGen.V2.fold_bound` | `V2.Sound.fold_bound` |
| `scan` | `StarkGen.V2.scan` | `V2.Sound.scan` |
| `proximity` at `T₁ = 25488`, `N₁ = N`, rewriting `25488 − 1 = 25487` | `StarkGen.V2.proximity` | `V2.Sound.proximity` |
| `fold₀_charge v2` | `StarkGen.V2.fold₀_charge : .. ≤ cost .fold₀` | (row cost) |

## Layer 5. Final sumcheck, residuals and the copy test

[Final.lean](StarkGen/Final.lean), model theorems.

```lean
theorem StarkGen.finalRounds_charge [Fintype A] [Nonempty A] (cfg) (z : A → K) (inj) (ha : 0 ≤ cfg.a)
    (h : 1 / |A| ≤ cfg.a) (t : Sequence A K cfg.f 1 2) : prob (event (erased z t)) ≤ cfg.rowCost .finalRounds
theorem StarkGen.residual_charge (cfg) (t : Polys K 2 (cfg.q - 1)) (z : E → K) (inj) (ha) (h : 1 / |E| ≤ cfg.a) :
    prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .residual
theorem StarkGen.finalBatch_charge (cfg) (t : Polys K 1 1) (z) (inj) (ha) (h) :
    prob (event fun w => cancel t (z w)) ≤ cfg.rowCost .finalBatch
theorem StarkGen.chain_start {n} {s t : Fin (n+1) → K[X]} {r} {a b z} (hs : Chain s r a z) (ht : Chain t r b z)
    (step : ∀ i, (s i).eval (r i) = (t i).eval (r i) → s i = t i) : a = b
abbrev StarkGen.CopyTrial (K) [Field K] (d₁ d₂ : ℕ) := Polys K 1 d₁ × (K → Polys K 1 d₂)
theorem StarkGen.conceal_bound (t : CopyTrial K d₁ d₂) {a} (ha : 0 ≤ a) (h : 1 / |K| ≤ a) :
    prob (event (conceal t)) ≤ (d₁ + d₂) * a
theorem StarkGen.copies_bound (t : Copies K L d₁ d₂) (ha) (h) : prob (event (both t)) ≤ L * ((d₁ + d₂) * a)^2
theorem StarkGen.copy_charge (cfg) (t : Copies K cfg.L (cfg.links * cfg.dLink) (4 * cfg.links)) (ha) (h) :
    prob (event (both t)) ≤ cfg.rowCost .copy
```

V2 instantiation, [V2Final.lean](StarkGen/V2Final.lean):

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| `conceal_bound` at `d₁ = 3192`, `d₂ = 532` | `StarkGen.V2.conceal_bound` | `V2.Sound.conceal_bound` |
| `copies_bound` at `L = 469` | `StarkGen.V2.copies_bound` | `V2.Sound.copies_bound` |
| `chain_start` | `StarkGen.V2.chain_start` | `V2.Sound.IOP.chain_start` |
| `copy_charge v2`, `residual_charge v2`, `finalBatch_charge v2`, `finalRounds_charge v2` | `StarkGen.V2.copy_row`, `residual_row`, `finalBatch_row`, `finalRounds_row : .. ≤ cost i` | (row costs) |

The V2 theorems `IOP.lastPair`, `IOP.weighted` and `IOP.sampled` read the payment-shaped `Air` and `Geometry` (obstruction O3) and are not restated.

## Layer 6a. The fifteen-stage transcript

[Transcript.lean](StarkGen/Transcript.lean), composed model theorem. `StarkGen.stage cfg m z x : Test → Stage` is V2's stage table with every message and coin type sized by the configuration (`Nodes K I₂` holds the three injective evaluation maps; the query coins are `Sample cfg I₂ := powersetCard cfg.q univ`, assumed nonempty, which `sample_nonempty` derives from `q ≤ |I₂ × Fin 4|`).

```lean
theorem StarkGen.local_bound (wf : cfg.WF) (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀)
    (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁) (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂)
    (len : Fintype.card I₂ = cfg.N₂) (ha : 1 / |E| ≤ cfg.a) (hb : 1 / |K| ≤ cfg.b)
    (hc : 1 / |Outside m| ≤ cfg.c) (inj : Injective z) (i : Test) (t : (stage cfg m z x i).message) :
    prob (event ((stage cfg m z x i).bad t)) ≤ cfg.rowCost i
theorem StarkGen.integrate (s : Test → Stage) (c : Test → ℚ) (p : Strategy s) (i)
    (h : ∀ t, prob (event ((s i).bad t)) ≤ c i) : prob (rowEvent s p i) ≤ c i
theorem StarkGen.split_miss (wf) (a u v S g α β q) (bad : miss cfg x a u v S g α β q) :
    (S.card ≤ cfg.T₁ - 1 ∧ q ⊆ S) ∨ exceptional x.x cfg.dO cfg.T₀ a g ∨
      ¬ lifts x.y cfg.d₁ cfg.T₁ u.channels α ∨ ¬ lifts x.z cfg.d₂ cfg.T₂ v.channels β
theorem StarkGen.accounted (wf) : failure cfg m z x p ⊆ groups (rowEvent (stage cfg m z x) p)
theorem StarkGen.transcript (wf) (p₀ p₁ p₂) (len) (ha hb hc) (inj) :
    prob (failure cfg m z x p) ≤ ErrorBound cfg
```

[Closed.lean](StarkGen/Closed.lean) supplies `p₀ p₁ p₂` from `prox_circle`, `prox_first`, `prox_second`:

```lean
theorem StarkGen.transcript_closed (wf : cfg.WF) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / |E| ≤ cfg.a) (hb : 1 / |K| ≤ cfg.b) (hc : 1 / |Outside m| ≤ cfg.c)
    (inj : Function.Injective z) : prob (failure cfg m z x p) ≤ ErrorBound cfg
theorem StarkGen.v2_transcript_closed (m) (z) (x : V2.Sound.Nodes K) (p : Strategy (V2.Sound.stage m z x))
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10) (hm : m.card = 2^31-1) (inj) :
    prob (V2.Sound.failure m z x p) ≤ R ∧ R < unit133
```

`failure` is the union of the fifteen loss events (`lost`) and the failure of joint interpolation on the common success set (`miss`). The masked-round loss is `wrong` (some round cancels); V2 records `falseSum`, and `locate` turns one into the other when `n = n' + 1`. Hypotheses retained by `transcript_closed`: well-formedness, the three atoms, an injective embedding `z : E → K`, injective evaluation maps (in `Nodes`), the size of `I₂`, and `Nonempty (Outside m)`, `Nonempty (Sample cfg I₂)`.

V2 instantiation, [V2Transcript.lean](StarkGen/V2Transcript.lean). The V2 stage table keeps its own types (`Triple`, `Coeff K`, `Sample`, `V2.Sound.Rounds`); each of its fifteen rows is proved from the parametric charge at `v2` through the restatements of layers 1 to 5.

| Parametric theorem | V2 corollary | V2 theorem matched by `rfl` |
|---|---|---|
| the fifteen parametric charges at `v2` | `StarkGen.V2.local_bound` | `V2.Sound.local_bound` |
| `integrate` with `c = cost` | `StarkGen.V2.transcript_rows` | `V2.Sound.transcript_rows` |
| `one_submission` with `v2_errorBound`, `v2_rowCost`, `v2_errorBound_lt` | `StarkGen.V2.transcript` | `V2.Sound.transcript` |

## Layer 6b. Extraction

### Part 1: the parametric AIR interface

[AIR-LEAN-INTERFACE.md](AIR-LEAN-INTERFACE.md) maps the AIR description format of the aspis-stark-air job and the verifier configuration onto the model and lists the static registration rules S1 to S7 under which the theorem applies, with the questions the format leaves open and the reading taken. `Config` now has a field `base` (base-field columns; V2: 27), and `Config.WF` a condition `shape : 4 ≤ n ∧ base + 2 ≤ cols` (V2: proved in `v2_wf` by `norm_num`).

[AirModel.lean](StarkGen/AirModel.lean) defines, for any configuration, the trace shape (`Row cfg = (Tail cfg × Fin 4) × Fin 4`, `Tail cfg = Fin (2^(n−4))`, `Col cfg = Fin cols`), `Geometry cfg I₂ B E K`, `Air cfg I₂ E K` (fields `terminal`, `weight`, `inactive`, `finalEval`, `queryWeight`, `rows : .. → Fin lanes → E`, `sums : .. → Fin helpers → E`, `maskTotal`, `link : (Fin base → Row → E) → Fin links → E[X]`), `Messages cfg I₂ B E K`, the received word and the affine batch, and a chain of `n` round polynomials for any `n`:

```lean
structure StarkGen.IOP.ChainN {n} (s : Fin n → K[X]) (r : Fin n → K) (start finish : K) : Prop
  -- empty : n = 0 → start = finish; first; step; last
theorem StarkGen.IOP.chain_eq {n} {s t : Fin n → K[X]} {r} {a b z : K}
    (hs : ChainN s r a z) (ht : ChainN t r b z)
    (safe : ¬ ∃ i, boundary (s i) ≠ boundary (t i) ∧ (s i).eval (r i) = (t i).eval (r i)) : a = b
```

The hypothesis `safe` is the negation of the masked-round loss `wrong` of `Transcript.lean` for the pair of chains, so the composed theorems use the failure event that `transcript_closed` bounds; V2's `falseSum` is not needed.

### Part 2: the extraction chain over `Air cfg`

V2's `Decision`, `Reconstruction`, `Support`, `QueryBinding`, `Binding`, `Semantic`, `Copy`, `Core`, `Extraction` and `Guarantee` modules are restated over any `cfg` with `cfg.WF` and any `Air cfg I₂ E K`:

| File | Headlines |
|---|---|
| [AirModel.lean](StarkGen/AirModel.lean) | `chain_eq`, `batch_split`, `reads_sample` |
| [IOPRecon.lean](StarkGen/IOPRecon.lean) | `Codes`, `listed`, `data`, `trace`; `lt_of_johnson`, `WF.dO_lt`, `WF.d₁_lt`, `WF.d₂_lt`, `WF.base_lt`, `WF.cols_gt`, `distinctNodes`, `base_descent` |
| [IOPSupport.lean](StarkGen/IOPSupport.lean) | `Enough`, `Hit`, `modelFailure`, `Safe`, `Oracles`, `Backwards`; `sizes`, `covered`, `safe_of_outside`, `recover`, `liftColumns` |
| [IOPFinal.lean](StarkGen/IOPFinal.lean) | `FinalTests`; `chainN_start`, `fold_binding`, `lastPair`, `weighted`, `sampled` |
| [IOPBinding.lean](StarkGen/IOPBinding.lean) | `OpeningTests`, `Pins`; `separate`, `circle_injective`, `circle_member`, `true_at`, `bindClaims`, `uniquePin` |
| [IOPSemantic.lean](StarkGen/IOPSemantic.lean) | `SemanticTests`, `ValidRows`, `Links cfg`, `LogUpSlots cfg`, `CopyTests`; `masked_eq`, `constraints`, `Links.pole`, `copy_links` |
| [IOPCore.lean](StarkGen/IOPCore.lean) | `EndpointLaw`, `Identities`, `Solution`, `FalseAcceptance`; `core`, `sound`, `false_implies_failure`, `model_bound`, `false_bound` |
| [IOPExtraction.lean](StarkGen/IOPExtraction.lean) | `Relation`, `RowLayout`, `extract`, `Unexplained`; `select`, `checked`, `read_trace`, `extract_solution`, `extraction`, `inclusion`, `no_witness`, `guarantee` |
| [IOPClosed.lean](StarkGen/IOPClosed.lean) | `guarantee_closed`, `false_bound_closed`, `guarantee_ok128` |
| [V2IOPBridge.lean](StarkGen/V2IOPBridge.lean) | `tapeEquiv`, `run_to`, `batch_v2`, `accept_to`, `codes_to`, `rowLayout_to`, `identities_to` |
| [V2IOP.lean](StarkGen/V2IOP.lean) | `guarantee_v2`, `false_bound_v2` |
| [V2IOPClosed.lean](StarkGen/V2IOPClosed.lean) | `guarantee_v2_closed`, `false_bound_v2_closed` |

**Composed model theorem** (`StarkGen.IOP.guarantee`, IOPExtraction.lean):

```lean
theorem guarantee (P : Prover cfg D m) (wf : cfg.WF) {bits layout slots}
    (C : Codes cfg D) (rows : RowLayout cfg D A perm R)
    (laws : ∀ r, Identities cfg D A m (run cfg D m P r) r p bits layout slots)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m =>
      Unexplained cfg D A m (run cfg D m P r) r scan perm R) ≤ ErrorBound cfg
```

Here `Unexplained` is `Accept ∧ ¬ ∃ v a, Solution v ∧ extract … = some a ∧ Valid cfg R a ∧ ∀ j i, D.b (a j i) = trace v j (perm i)`: the verifier accepts and the extractor does not return a valid AIR witness that agrees with the listed codewords. The bound is `ErrorBound cfg` and nothing else. V2's `guarantee` also carries only its `R` together with the side fact `R < unit133`, so no extra term is needed: `ErrorBound v2 = R` (`v2_errorBound`).

- `guarantee_closed` (IOPClosed.lean) drops `p₀`, `p₁` and `p₂`. They are discharged by `prox_circle`, `prox_first` and `prox_second` from the BCH+25 Theorem 4.6 port of ArkLib.
- `false_bound` and `false_bound_closed` bound `FalseAcceptance` by `ErrorBound cfg` with the same premises except `rows`.
- `guarantee_ok128` adds `ok : cfg.withM31.ok128 = true`, `hf : Nat.card E = (2^31-1)^5`, `hg : Nat.card K = (2^31-1)^10` and `hm : m.card = 2^31-1`, and concludes `≤ 1 / 2^128`.

**Wrong and falseSum.** V2's `Safe` uses `falseSum`. The parametric `Safe` uses `StarkGen.lost`, whose masked-round component is the event `wrong` of `Transcript.lean`, and `constraints` is proved through `chain_eq` and `masked_eq`. `modelFailure cfg … = failure cfg … ∪ event (Hit ∧ ¬Enough)`, so `model_bound` charges exactly the failure event that `transcript_closed` bounds.

**V2 recovery.**

```lean
example : type_of% @V2.Sound.IOP.guarantee   = type_of% @guarantee_v2   := rfl
example : type_of% @V2.Sound.IOP.false_bound = type_of% @false_bound_v2 := rfl
```

Both `example`s are in V2IOP.lean, lines 194 and 224. `guarantee_v2` is stated with V2's types and V2's premises `BCH25_Theorem_4_6 K`, `hf`, `hg` and `hm`, and concludes `… ≤ R ∧ R < unit133`. Its proof instantiates the generic `guarantee` at `v2` and discharges the premises as follows:
- `p₀`, `p₁` and `p₂` come from `prox_of_row bch hg`;
- `wf` comes from `v2_wf`;
- the probability moves across the tape equivalence `tapeEquiv` by `prob_le_of_equiv`;
- every V2 tape on which V2's event holds maps to a generic tape on which the generic event holds (`unexplained_to`, `falseAcceptance_to`).

So V2's own `guarantee` and `false_bound` are corollaries of the parametric theorem. This is a proved corollary, not a `type_of%` equality between the generic and V2 objects. Those types differ:
- out-of-domain points are `Triple E` in V2 and `Fin 3 → E` here (`tripleEquiv`);
- `Chain` becomes `ChainN`;
- V2 writes the affine batch with `Fin.succ` (`batch_v2`);
- `Line₁` carries a different `DecidableEq` instance, which changes `saved`, `decode` and `extract` up to instance.

The translation lemmas are in V2IOPBridge.lean. `guarantee_v2_closed` and `false_bound_v2_closed` (V2IOPClosed.lean) are the same statements without `BCH25_Theorem_4_6 K`. The type of `guarantee_v2_closed` is checked by `rfl` against V2's statement written out without that premise (line 77).

**Hypotheses relative to V2.**
- *Retained with the same content, sized by cfg:* `Codes`, `Identities`, `Oracles`, `FinalTests`, `OpeningTests`, `SemanticTests`, `CopyTests`, `RowLayout`, `Accept` and `Solution`.
- *Added:* `wf : cfg.WF`, where V2 checks the same numeric facts by `decide`. `circle_injective` and `circle_member` also carry `cfg.d₁ < card (Line₁ I₂)`, because V2 fixes `Line₂ = Fin 524288`; `core` derives it from `b.size`, so it does not reach any composed theorem.
- *Changed in form:* V2's `BCH25_Theorem_4_6 K`, `hf`, `hg` and `hm` become `p₀`, `p₁`, `p₂`, `len`, `ha`, `hb` and `hc`. At V2 all of them are discharged.
- *Indexed by `Fin k`:* `Pins` and `EndpointLaw` quantify over `i : Fin k` with exponent `dO/2` (512 at V2), and `Accept.distinct` is pairwise over `Fin k`.
- *Width:* `Relation` carries `width ≤ lanes`, and V2's 31 is reached by `castLE`.
- *LogUp slots:* `CopyTests` takes `slots : LogUpSlots cfg` (two LogUp lanes and four helper-sum indices; at V2, lanes 31 and 32 and sums (0,1) and (2,3), named `slotsV2`).

V2's `core`, `extract_solution`, `model_bound` and `inclusion` are not restated one by one at V2: V2's `model_bound` and `inclusion` are about V2's own `modelFailure` set, and moving them across would need an event-equivalence proof. They are used inside the two composed corollaries. `Prefixes.lean` is not ported, because the chain does not use it.

**Statement class.**
- `guarantee`, `false_bound` and their closed forms are composed model theorems: an accepted proof yields a valid witness of the registered AIR, except with probability `ErrorBound cfg`. They assume the IOP identities `laws` and the row layout `rows` of the registered `Air`.
- `guarantee_v2` and `false_bound_v2` are model theorems at the V2 instance, the 133-link `lean436` layout (see "Copy-link count" below).
- None of them is a refinement of the Rust verifier, and zero knowledge is out of scope.

In AirModel.lean, local duplicates of `dot`, `boundary`, `fold`, `dual`, `channels` and `Basis`, which were identical to V2's, were replaced by `open V2.Sound.IOP (...)` so that V2's lemmas apply directly. `coef` became `cw`. No committed file other than `IOPRecon.lean` imports AirModel.

## Enabled-links parameter

An `enabledLinks ≤ links` field used only in the copy charge would replace the compare degree `links · dLink` by `enabledLinks · dLink`. The description can fix such a bound on its own. In the AIR format (aspis-stark-air `AIR-FORMAT.md`, copy entries `cond`/`cond_pub` and rule S5), every pair is either unconditional or gated by one literal of one bit-typed public input. So for any statement

    enabled ≤ #unconditional + Σ_b max(#pairs gated on b = 1, #pairs gated on b = 0),

and the validator can compute this in one pass over the copy table. The bound is exact when the public bits are free. For the payment table it gives 91 + max(7, 1) + 20 · max(1, 1) = 118, which is the count `enabledCountNK` proves in `nkmodel/Copy.lean`.

The gain is immaterial. With `enabledLinks = 118` the generic copy degree falls from 3892 to 118 · 24 + 4 · 139 = 3388, moving the copy term from 2^-277.27 to 2^-277.67 (computed). The copy term sits about 144 bits below the query term in every configuration of the registration table, so `ErrorBound` changes by a relative 2^-147 or less. Adding the field would need a generic lemma bounding the enabled set by the computed count, plus a validator rule, in exchange for no visible change in bits. The registered path therefore keeps `links` in the copy charge. If the field is ever added, the validator should compute it from the gating structure, never take it from the registrant.

## Registration check for 128 bits

[Registration.lean](StarkGen/Registration.lean). `Config.ok128 : Config → Bool` is `decide` of the proposition `Ok128 cfg`: the conditions of `Config.WF` as one conjunction (`WFc`), the three side conditions `T₁ − 1 ≤ N₁`, `q ≤ T₁ − 1`, `0 < N₁` of the symbolic query bound, and `upper cfg ≤ 1/2^128`, where `upper` is `ErrorBound` with the query charge `C(T₁−1, q)/C(N₁, q)` replaced by `((T₁−1)/N₁)^q`. It is computable from the configuration alone (natural-number and rational comparisons).

```lean
theorem StarkGen.Config.errorBound_le_upper {cfg : Config} (h₁ : cfg.T₁ - 1 ≤ cfg.N₁)
    (h₂ : cfg.q ≤ cfg.T₁ - 1) (h₃ : 0 < cfg.N₁) : ErrorBound cfg ≤ cfg.upper
theorem StarkGen.Config.ok128_sound {cfg : Config} (h : cfg.ok128 = true) :
    cfg.WF ∧ ErrorBound cfg ≤ 1 / 2^128
theorem StarkGen.transcript_ok128 (cfg : Config) (m : Finset E) [Nonempty (Outside m)]
    [Nonempty (Sample cfg.withM31 I₂)] (z : E → K) (x : Nodes K I₂) (p : Strategy (stage cfg.withM31 m z x))
    (ok : cfg.withM31.ok128 = true) (len : Fintype.card I₂ = cfg.N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10) (hm : m.card = 2^31-1)
    (inj : Function.Injective z) : prob (failure cfg.withM31 m z x p) ≤ 1 / 2^128
```

`Config.withM31` sets `a, b, c` to `atom`, `atom²`, `accepted` (`Sound/Numbers.lean`), the atoms of the degree-5 and degree-10 extensions of M31 and of the degree-5 extension outside a set of `p` points; `transcript_ok128` discharges the atom premises of `transcript_closed` with `field_atom`, `extension_atom` and `outside_atom`. Statement class: `ok128_sound` is a model theorem about the numbers; `transcript_ok128` is a composed model theorem. For BabyBear (`p = 15·2^27 + 1`) or KoalaBear (`p = 2^31 − 2^24 + 1`) `ok128` and `ok128_sound` are unchanged (they hold for any atoms); what changes is `withM31`: the atoms become `1/p^d` rounded up for the extension degrees used, and the analogues of `field_atom`, `extension_atom` and `outside_atom` must be proved for those fields. The binomial query charge is bounded by `queryCharge_le` (each factor `(T₁−1−i)/(N₁−i) ≤ (T₁−1)/N₁`); no binomial coefficient or large power is evaluated in a proof. The file ends with `#eval v2.ok128`, a compiled evaluation (not a proof), whose output `true` is in the build log.

### Error bound of the scoping configurations (computed, not proved)

Values of `−log₂ ErrorBound cfg` computed in exact rational arithmetic outside Lean (Python `fractions`), for the six rows `n/b/q` of the scoping study's capacity table, with `dR = 27`, the V2 circuit counts (`lanes = 33`, `helpers = 4`, `links = 133`, `dLink = 24`, `openings = 4`, `k = 3`), `dF = 6`, `f = n − 4`, the M31 atoms, and the analysis parameters derived as in `AIR-LEAN-INTERFACE.md` section 4 (`T₀` least with `121·dO·N₀ ≤ 100·T₀²`, `T₂ = ⌈T₀/16⌉`, `T₁ = 4T₂`, least caps satisfying `Config.WF`, Johnson list bound `L`). At V2 (`10/13/21`) the derived `T` and `L` are V2's; the derived caps are smaller than V2's `k0, k1, k2`, which does not change the bits to two decimals (V2's `R` is `2^−133.55`). Rows with `n + b > 23` exceed the verifier's limit `n + log_blowup ≤ 23` and are listed for comparison only.

| n/b/q | n+b | L | T₀, T₁, T₂ | 30 cols | 70 cols | 100 cols | largest term | second term |
|---|---:|---:|---|---:|---:|---:|---|---|
| 10/13/21 | 23 | 469 | 101,951, 25,488, 6,372 | 133.55 | 133.55 | 133.55 | queries (133.62) | masked (138.05) |
| 12/13/21 | 25 | 469 | 407,801, 101,952, 25,488 | 133.52 | 133.52 | 133.52 | queries (133.62) | masked (137.79) |
| 14/10/27 | 24 | 162 | 576,717, 144,180, 36,045 | 131.28 | 131.28 | 131.28 | queries (131.29) | masked (139.10) |
| 18/10/27 | 28 | 162 | 9,227,469, 2,306,868, 576,717 | 131.28 | 131.28 | 131.28 | queries (131.29) | masked (138.74) |
| 16/8/34 | 24 | 79 | 1,153,434, 288,360, 72,090 | 131.32 | 131.32 | 131.32 | queries (131.33) | masked (139.94) |
| 20/8/34 | 28 | 79 | 18,454,938, 4,613,736, 1,153,434 | 131.32 | 131.32 | 131.32 | queries (131.33) | masked (139.62) |

The query charge dominates every row; the second term is the masked sumcheck `n·dR·L·a`. The column count enters only through the affine-batch charge `((cols − 1)·K₀ + 2L)·b`, which is below `2^−250` in every row, so the bits agree at 30, 70 and 100 columns. All six rows clear 128 bits. The symbolic upper bound used by `ok128` (query charge `((T₁−1)/N₁)^q`) is within 0.01 bits of the exact value in every row: 133.54, 133.52, 131.28, 131.28, 131.32, 131.32.

## Copy-link count: 133 in the V2 model, 139 in the Rust verifier

The two counts describe two different payment circuits. Both count copy links (matched producer/consumer pairs, gated ones included), not patterns and not links folded into another test.

**Three layouts.**
- `lean436/P6/Parameters.lean` (`edges`, lines 53-187; `length_edges : edges.length = 133`, line 189; `Link = Fin 133` in `lean436/Sound/Copy.lean`, line 10) is the original payment layout. Three of its edges go through row 1018: index 17 `⟨1,0,⟨507,0,0,10⟩,⟨1018,0,2,10⟩⟩`, index 19 `⟨2,0,⟨507,1,0,10⟩,⟨540,1,0,10⟩⟩` and index 20 `⟨0,0,⟨1018,0,2,10⟩,⟨528,0,10,10⟩⟩`.
- Option B3 (`b3model/stage.py`, `schedule()`, lines 35-49) generates `edgesB3` from `pin5.sentinel_v2_pin5.build_copy_schedule_24_pin5()`. It asserts 138 links with `tag = 0x44000000 + i` and no endpoint in rows 1018 or 1019. B3 replaces the three edges above with two direct edges (Rust tags 18 and 19: row 507 slot 0 to row 540 slot 1 under the withdrawal gate, and row 507 slot 1 to row 528 slot 0 under the transfer gate). It also appends six edges (tags 132-137: 427 to 464, 427 to 512, 475 to 492, 475 to 508, 523 to 444 and 523 to 460), which gives 133 - 3 + 2 + 6 = 138. `refine/CopyPairRefine.lean` refines the 138-entry Rust table (`COPY_LINKS_24_COUNT = 138#usize`, line 542).
- The split-key circuit (V2-PIN-8 onward, `nkmodel/Base.lean`, lines 33-42) defines `LinkNK = Fin 139` and `edgesNK = edgesB3 ++ [⟨0,0,⟨59,0,0,10⟩,⟨0,0,10,10⟩⟩]` (link 138 copies `ak`, proved in `countNK : edgesNK.length = 139`).

**Rust against Lean.** `COPY_LINKS_24` in `crates/aspis-statement/src/pool_v1/f5w24_copy.rs` (lines 15 and 52-190) has 139 entries. Entry for entry, the (tag, gate kind, gate level, producer row and slot, consumer row and slot, pattern) fields equal `build_copy_schedule_24_pin5()` followed by the NK link: 0 mismatches over 139 entries, checked by a script that parses the Rust table. Against the 133-edge P6 list, nine Rust entries have no P6 counterpart (tags 18, 19, 132-137 and 138), and three P6 edges (17, 19 and 20) have no Rust counterpart. The first positional divergence is at index 17. So "six missing links" is the net count; the layouts actually differ by nine added and three removed edges.

**Bridging theorem.** No theorem relates the 139-entry Rust table to the 133-link model. The bridge goes to the 139-link NK model, in `nkrefine/VerifierCopyNK.lean`, line 1998:

```
theorem evaluate_pair_with_selectors_24_nk_refines
    (openings : Array Quintic 24#usize) (h1_z h2_z : Quintic)
    (sel : Selectors24) (lam1 chi1 lam2 chi2 : Quintic)
    (append_index : U64) (variant : Variant24)
    (s : Payment.Statement) (x : Fin 10 → F) (a : Payment.Opening) (z : Challenges F)
    (hopen : ∀ (k : ℕ) (hk : k < 24), ∃ q, openings.val[k]? = some q ∧ CanonF q ∧ absF q = a 0 (baseCol ⟨k, by omega⟩))
    (ch1 : CanonF h1_z) (vh1 : absF h1_z = a 0 27) (ch2 : CanonF h2_z) (vh2 : absF h2_z = a 0 28)
    (hsel : SelectorsOK sel x)
    (clam1 : CanonF lam1) (vlam1 : absF lam1 = z.1.1) (cchi1 : CanonF chi1) (vchi1 : absF chi1 = z.1.2)
    (clam2 : CanonF lam2) (vlam2 : absF lam2 = z.2.1) (cchi2 : CanonF chi2) (vchi2 : absF chi2 = z.2.2)
    (hidx : append_index.val = s.appendIndex) (hvar : VariantMatches variant s)
    (copy : CopyPairTerminal24)
    (hrun : AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24
              openings h1_z h2_z sel lam1 chi1 lam2 chi2 append_index variant = Result.ok copy) :
    CanonF copy.active ∧ absF copy.active = NKCopy.activeAtNK x ∧
    CanonF copy.residual1 ∧ absF copy.residual1 = NKCopy.helperAtNK s x a z.1 (a 0 27) ∧
    CanonF copy.residual2 ∧ absF copy.residual2 = NKCopy.helperAtNK s x a z.2 (a 0 28)
```

`helperAtNK` (`nkmodel/Degree.lean`, line 42) evaluates through `edgeNK`, the 139-link schedule. The same theorem is reused by `complete9/RevSemanticNK9.lean` (line 1097) and `nkwallet/join/ArithTerminalNK.lean` (line 1019).

**Which charge applies.** The copy stage of the 139-link circuit is bounded in `nkmodel/StagesNK.lean` by `copies_bound_nk : prob (event (both (copiesNK s D C t))) ≤ copyCostNK` (line 107), where `copyCostNK = 469 * (3346 * atom)^2` (`nkmodel/CostNK.lean`, line 197). The degree 3346 is not a per-link formula:
- at most 118 of the 139 links are enabled for any statement (`enabledCountNK`, `nkmodel/Copy.lean`, line 388), so `compare` has degree at most 118 · 24 = 2832 (`compareBoundNK`, line 502);
- `guard · numerator` has degree at most 279 + 235 = 514 (`numeratorBoundNK`, line 520).

`copyCostNK_le_charge : copyCostNK ≤ Sound.cost .copy` (CostNK.lean, line 199) compares this with the V2 charge `469 * (3724*a)^2` (`lean436/Sound/Charges.lean`, line 24; 3724 = 133 · 24 + 4 · 133). The release bound `errorNK` uses `costNK`, which is `copyCostNK` for the copy row (CostNK.lean, lines 223-250).

So the charge with links = 133 does not undercount what the Rust verifier checks: the proved charge for the 139-link verifier is smaller. That holds because of the enabled-count bound, not because 133 is the right count. The generic StarkGen formula `L · ((links · dLink + 4 · links) · a)^2` counts every link as enabled. For the Rust table it must be registered with links = 139, which gives copyDeg = 139 · 24 + 4 · 139 = 3892:

| copy degree | source | copy term |
|---:|---|---:|
| 3346 | `copyCostNK`, proved for the 139-link circuit | 2^-277.710 |
| 3724 | V2 model, links = 133 | 2^-277.401 |
| 3892 | StarkGen formula, links = 139 | 2^-277.274 |

(computed with atom = ⌈2^256/p^5⌉/2^256, p = 2^31 - 1.)

R at V2 is about 2^-133.55 and is dominated by the query term. Moving the copy term from 3724 to 3892 adds about 2^-280.3 to R, a relative change of about 2^-146.7, so R in bits is unchanged at the stated precision.

**Consequence for StarkGen.** `StarkGen.v2` and the `type_of%` corollaries of layers 1-6 instantiate the `lean436` model, which has the 133-link original layout. They reproduce the V2 model's theorems exactly. They are not a model of the current Rust verifier's copy graph; that is `nkmodel` (`edgesNK`, 139 links, `copyCostNK`). The numerical claim for the current verifier does not change, because `errorNK` already charges the 139-link copy stage and that charge is below the V2 allowance. This is a correction to how the StarkGen V2 instantiation is described, not to any bound. A parametric instance for the current circuit is `Air` at a Config with `links := 139` (copyDeg 3892, still below 2^-277). A sharper instance would add an "enabled links" parameter to reach 3346. Neither is built.

## Build receipts

All compiles ran on BUILD_HOST with `check.sh`, one `lake env lean -j1 -M7000 -DElab.async=false` per file in its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`. The workspace holds a fresh `lib/` built from this branch's `lean436`, `bchlink/vendor` and `starkgen` sources only; Mathlib, Batteries and Aesop are read from the pinned Aeneas Lean backend (revision `0d21a9ec7bbbb110110cacc14464a47fd71c8705`, Mathlib `9d581dff`, `Aeneas.olean` not imported) with Lean 4.36.0-rc2 (`b35cb10c`). LEAN_PATH roots, in order: workspace `lib`, `$AENEAS_LEAN/.lake/build/lib/lean`, and `$AENEAS_LEAN/.lake/packages/*/.lake/build/lib/lean`. No other workspace's compiled objects are on the path. The V2 modules in the import closure (17 files from `Sound/`) were compiled from the unchanged sources; their receipts are in [runs.tsv](runs.tsv) (columns: target, exit status, wall seconds, peak RSS KiB, swaps, source SHA-256). `#print axioms` output is in [axioms.txt](axioms.txt).

| Target | Source SHA-256 | Exit | Wall s | Peak RSS KiB | Swaps | `#print axioms` |
|---|---|---:|---:|---:|---:|---|
| `StarkGen/Config.lean` | `673fc567…` | 0 | 1.61 | 2,214,356 | 0 | `v2_wf`, `v2_rowCost`, `v2_errorBound`, `v2_errorBound_lt`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Sumcheck.lean` | `38d98217…` | 0 | 1.91 | 2,474,708 | 0 | all eight headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2Sumcheck.lean` | `5487b7d8…` | 0 | 1.71 | 2,454,888 | 0 | all seven corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Batching.lean` | `35b44ead…` | 0 | 1.70 | 2,207,776 | 0 | all nine headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2Batching.lean` | `8ca085dd…` | 0 | 1.28 | 2,197,596 | 0 | all three corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/OOD.lean` | `e78bcf33…` | 0 | 1.61 | 2,207,240 | 0 | all six headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2OOD.lean` | `41bfb788…` | 0 | 1.73 | 2,215,808 | 0 | all five corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/ProxProof.lean` | `615550da…` | 0 | 3.13 | 3,219,796 | 0 | `prox_of_johnson`, `prox_circle`, `prox_first`, `prox_second`, `v2_bch`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Folds.lean` | `4de73f03…` | 0 | 2.13 | 2,219,188 | 0 | all eleven headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2Folds.lean` | `057f39ff…` | 0 | 1.50 | 2,207,476 | 0 | all eight corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Final.lean` | `2ec35383…` | 0 | 2.35 | 2,463,920 | 0 | all seven headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2Final.lean` | `a855e181…` | 0 | 1.45 | 2,455,184 | 0 | all seven corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Transcript.lean` | `30d00165…` | 0 | 2.12 | 2,475,228 | 0 | all seven headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2Transcript.lean` | `dda082e1…` | 0 | 1.62 | 2,456,640 | 0 | all three corollaries: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Config.lean` (with `base`, `shape`) | `977210a3…` | 0 | 1.54 | 2,220,388 | 0 | `v2_wf`, `v2_rowCost`, `v2_errorBound`, `v2_errorBound_lt`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Registration.lean` | `709e9420…` | 0 | 2.50 | 3,204,100 | 0 | `errorBound_le_upper`, `ok128_sound`, `transcript_ok128`: `propext, Classical.choice, Quot.sound`; `wf_of_WFc`: `propext, Quot.sound` |
| `StarkGen/AirModel.lean` | `126ff487…` | 0 | 1.48 | 2,487,956 | 0 | `chain_eq`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/Closed.lean` | `420805ad…` | 0 | 2.14 | 3,199,772 | 0 | `transcript_closed`, `v2_transcript_closed`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/AirModel.lean` | `efd85d7a…` | 0 | 1.91 | 2,501,104 | 0 | `chain_eq`, `batch_split`, `reads_sample`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPRecon.lean` | `7a5b5f68…` | 0 | 1.28 | 2,479,728 | 0 | all headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPSupport.lean` | `a7210f3e…` | 0 | 1.66 | 2,487,288 | 0 | all headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPFinal.lean` | `27c5c3e0…` | 0 | 1.29 | 2,473,652 | 0 | all headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPBinding.lean` | `6546f8e8…` | 0 | 1.62 | 2,482,096 | 0 | all headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPSemantic.lean` | `832ac11c…` | 0 | 1.86 | 2,489,728 | 0 | all headlines: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPCore.lean` | `3825943c…` | 0 | 1.29 | 2,470,488 | 0 | `core`, `sound`, `model_bound`, `false_bound` and the rest: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPExtraction.lean` | `a72d7e78…` | 0 | 1.47 | 2,483,796 | 0 | `extract_solution`, `inclusion`, `guarantee` and the rest: `propext, Classical.choice, Quot.sound` |
| `StarkGen/IOPClosed.lean` | `a2ab44a8…` | 0 | 1.39 | 3,208,768 | 0 | `guarantee_closed`, `false_bound_closed`, `guarantee_ok128`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2IOPBridge.lean` | `14e88e79…` | 0 | 3.38 | 3,358,364 | 0 | all translation lemmas: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2IOP.lean` | `e96935ac…` | 0 | 2.07 | 3,295,728 | 0 | `guarantee_v2`, `false_bound_v2`: `propext, Classical.choice, Quot.sound` |
| `StarkGen/V2IOPClosed.lean` | `4f236550…` | 0 | 1.58 | 3,490,260 | 0 | `guarantee_v2_closed`, `false_bound_v2_closed`: `propext, Classical.choice, Quot.sound` |

The layer 6b part 2 rows (after the line `# layer 6b part 2` of `runs.tsv`) are a second, independent compile of the twelve files in a separate workspace, reusing the cached objects of the coherent rebuild. The sources are byte-identical to those compiled first, and all 58 `#print axioms` lines of the twelve files are `[propext, Classical.choice, Quot.sound]`. The first compile's receipts, including failed attempts, are under `# layer 6b part 2, first compile`.

Layers 4 to 6a were compiled after the line `# layer 4` of `runs.tsv` against the objects of the coherent rebuild. The ArkLib and CompPoly cone of `ProxProof.lean` (181 files from `bchlink/vendor`, byte-identical to the vendored sources, compiled with `-DautoImplicit=false` as in `bchlink/check.py`) took 434.6 s of total wall time with a peak RSS of 1,712,736 KiB (`ReedSolomon/MutualCorrelatedAgreement/Johnson/Curves.lean`) and no swaps. A final `check.sh` pass over all fifteen StarkGen targets found every module current under the dependency keys. After `Config` gained the field `base` and the condition `shape`, every module was recompiled in a fresh workspace (line `# layer 6b workspace` of `runs.tsv`), including the ArkLib cone; the StarkGen rows of the table give the receipts of that rebuild where the wall time or RSS changed (`ProxProof`, `Closed`, `Config`), and the other StarkGen modules recompiled with unchanged sources and exit 0.

The table records the coherent rebuild after the line `# coherent rebuild with dependency keys` in `runs.tsv`, in which every module of the closure (20 V2 modules and 7 StarkGen modules) was recompiled in one pass. The first version of `check.sh` keyed each module on its own source only, so after `Config.lean` changed it reused the compiled `Sumcheck`, `V2Sumcheck`, `Batching` and `V2Batching` objects; the current version keys each module on its source and the keys of its local imports.

Failed attempts are kept in `runs.tsv`: `Config.lean` (`76a4e95a…`, exit 1, misplaced namespace for `WF`), `Batching.lean` (`6a7c1ef8…`, exit 1, a cast of the domain size inside `Prox`, replaced by an explicit cardinality argument), `OOD.lean` (`2b9cc584…`, a cast) and `V2OOD.lean` (`e0cd5030…`, `Fin 3` inferred as `Fin (Nat.succ 2)`). In layers 4 to 6a: `check.sh` read imports line by line and missed the `public import` form and the wrapped import lines of the vendored ArkLib sources (two exit-1 rows, `CurveBridge.lean` and `Ordinary/Equation.lean`, object of an import not yet built); `Folds.lean` (`ff21b74d…`, an implicit degree left unassigned in `backwards`), `V2Folds.lean` (`fb04f4fe…`, name resolution chose `StarkGen.joint` over `V2.Sound.joint`, and a decidability instance on `Finset` equality differed until `DecidableEq I₂` was added to `proximity`), `Final.lean` (`e0679484…`, `Chain` lives in `V2.Sound.IOP`), `V2Final.lean` (two attempts, a name clash on `CopyTrial` and a missing `Nonempty E`), `Transcript.lean` (`9036575b…`, a decidability instance on the tape type, resolved by the generic `one_submission`) and `V2Transcript.lean` (`897419d2…`, name clashes on `Nodes` and `local_bound`).
