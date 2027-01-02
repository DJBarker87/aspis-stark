import StarkGen.Sumcheck
import StarkGen.OOD
import StarkGen.Folds
import StarkGen.Final

/-!
# Layer 6a: the fifteen-stage transcript for any configuration

Composed model theorem. `stage cfg m z x` is the V2 stage table of
`Sound/Transcript.lean` with every message type and every coin space sized by
the configuration: the second fold line is an arbitrary finite type `I₂` of
`N₂` points, the first line `I₂ × Fin 4` and the circle domain
`(I₂ × Fin 4) × Fin 4`. Each row is charged by the corresponding parametric
charge of layers 1 to 5, so a prover strategy that sees only earlier coins
makes the failure event of one transcript have probability at most
`ErrorBound cfg`.

Premises: well-formedness, the three atoms (`1/|E| ≤ a`, `1/|K| ≤ b`,
`1/|E \ m| ≤ c`), an injective embedding `z : E → K`, injective evaluation
maps, `Fintype.card I₂ = N₂`, and the proximity premise `Prox` for the three
codes (discharged from ArkLib in `StarkGen/Closed.lean`).

The masked-round row records `wrong` (some round cancels) rather than V2's
`falseSum`; for `n = n' + 1` the deterministic `locate` of layer 1 turns
`falseSum` into `wrong`.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

/-- Injective evaluation maps on the three domains. -/
structure Nodes (K I₂ : Type) where
  x : (I₂ × Fin 4) × Fin 4 → K
  y : I₂ × Fin 4 → K
  z : I₂ → K
  ix : Function.Injective x
  iy : Function.Injective y
  iz : Function.Injective z

/-- The query coins: a uniform `q`-subset of the first line. -/
abbrev Sample (cfg : Config) (I₂ : Type) [Fintype I₂] :=
  ↥((univ : Finset (I₂ × Fin 4)).powersetCard cfg.q)

/-- The order records the position of each draw in a fixed enumeration of
the set. Only the hit test projects away the permutation. -/
abbrev OrderedSample (cfg : Config) (I₂ : Type) [Fintype I₂] :=
  Sample cfg I₂ × Equiv.Perm (Fin cfg.q)

theorem sample_nonempty (cfg : Config) {I₂ : Type} [Fintype I₂]
    (h : cfg.q ≤ Fintype.card (I₂ × Fin 4)) : Nonempty (Sample cfg I₂) :=
  Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe, card_powersetCard, card_univ]
    exact Nat.choose_pos h)

variable {E K I₂ : Type} [Field E] [Fintype E] [Field K] [Fintype K] [Fintype I₂]
  (cfg : Config) (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  (z : E → K) (x : Nodes K I₂)

theorem ordered_charge (len : Fintype.card (I₂ × Fin 4) = cfg.N₁) (t : Finset (I₂ × Fin 4)) :
    prob (event fun w : OrderedSample cfg I₂ => t.card ≤ cfg.T₁ - 1 ∧ w.1.val ⊆ t) ≤
      cfg.rowCost .queries := by
  have h := sections (Equiv.refl (OrderedSample cfg I₂))
    (fun _ => event fun s : Sample cfg I₂ => t.card ≤ cfg.T₁ - 1 ∧ s.val ⊆ t)
    (fun _ => query_charge cfg len t)
  simpa only [Equiv.refl_apply, occurs] using h

/-- The stage table of the configuration. -/
def stage : Test → Stage
  | .copy => ⟨(E × E) × E × E, Copies E cfg.L (cfg.links * cfg.dLink) (4 * cfg.links), both⟩
  | .theta => ⟨E, Polys E cfg.L (cfg.lanes - 1), cancel⟩
  | .equality => ⟨Fin cfg.n → E, Sequence E E cfg.n cfg.L 1, erased id⟩
  | .mu => ⟨E, Polys E cfg.L cfg.helpers, cancel⟩
  | .eta => ⟨E, Polys E cfg.L 1, cancel⟩
  | .masked => ⟨Fin cfg.n → E, Rounds E cfg.n cfg.L cfg.dR, wrong⟩
  | .ood => ⟨Fin cfg.k → Outside m, Candidates E cfg.cols cfg.L cfg.dO,
      fun t => ambiguous t Subtype.val⟩
  | .affineBatch => ⟨Coeff K (cfg.cols - 1), Batch K (cfg.cols - 1) cfg.L ((I₂ × Fin 4) × Fin 4),
      fun t w => exceptional x.x cfg.dO cfg.T₀ t w ∨ projected t w⟩
  | .kappa => ⟨E, Polys K cfg.L cfg.claims, fun t w => cancel t (z w)⟩
  | .fold₀ => ⟨K, Fold (I₂ × Fin 4) K cfg.L cfg.dF,
      fun t w => ¬ lifts x.y cfg.d₁ cfg.T₁ t.channels w ∨ cancel t.discrepancy w⟩
  | .fold₁ => ⟨K, Fold I₂ K cfg.L cfg.dF,
      fun t w => ¬ lifts x.z cfg.d₂ cfg.T₂ t.channels w ∨ cancel t.discrepancy w⟩
  | .queries => ⟨OrderedSample cfg I₂, Finset (I₂ × Fin 4),
      fun S w => S.card ≤ cfg.T₁ - 1 ∧ w.1.val ⊆ S⟩
  | .residual => ⟨E, Polys K 2 (cfg.q - 1), fun t w => cancel t (z w)⟩
  | .finalBatch => ⟨E, Polys K 1 1, fun t w => cancel t (z w)⟩
  | .finalRounds => ⟨Fin cfg.f → E, Sequence E K cfg.f 1 2, erased z⟩

/-- Every row of the stage table is charged by its row cost. -/
theorem local_bound (wf : cfg.WF)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) (inj : Function.Injective z)
    (i : Test) (t : (stage cfg m z x i).message) :
    prob (event ((stage cfg m z x i).bad t)) ≤ cfg.rowCost i := by
  have len₁ : Fintype.card (I₂ × Fin 4) = cfg.N₁ := by
    rw [Fintype.card_prod, Fintype.card_fin, len, wf.fold₁.1, mul_comm]
  have len₀ : Fintype.card ((I₂ × Fin 4) × Fin 4) = cfg.N₀ := by
    rw [Fintype.card_prod, Fintype.card_fin, len₁, wf.fold₀.1, mul_comm]
  cases i <;> dsimp only [stage] at t ⊢
  · exact copy_charge cfg t wf.a_nonneg ha
  · exact theta_charge cfg t wf.a_nonneg ha
  · exact equality_charge cfg id Function.injective_id wf.a_nonneg ha t
  · exact mu_charge cfg t wf.a_nonneg ha
  · exact eta_charge cfg t wf.a_nonneg ha
  · exact masked_charge cfg t wf.a_nonneg ha
  · exact ood_charge cfg t Subtype.val Subtype.val_injective wf.c_nonneg hc
  · exact affine_charge cfg p₀ len₀ x.x x.ix t wf.b_nonneg hb
  · exact kappa_charge cfg t z inj wf.a_nonneg ha
  · exact fold₀_charge cfg p₁ len₁ x.y x.iy t wf.b_nonneg hb
  · exact fold₁_charge cfg p₂ len x.z x.iz t wf.b_nonneg hb
  · exact ordered_charge cfg len₁ t
  · exact residual_charge cfg t z inj wf.a_nonneg ha
  · exact finalBatch_charge cfg t z inj wf.a_nonneg ha
  · exact finalRounds_charge cfg z inj wf.a_nonneg ha t

/-- Integration over the coins of the other stages, for any row costs. -/
theorem integrate (s : Test → Stage) (c : Test → ℚ) (p : Strategy s) (i : Test)
    (h : ∀ t, prob (event ((s i).bad t)) ≤ c i) :
    prob (rowEvent s p i) ≤ c i := by
  let e := Equiv.piSplitAt i (fun j => (s j).coins)
  let past := fun r : (∀ j : {j : Test // j ≠ i}, (s j).coins) =>
    fun j : {j : Test // j.ctorIdx < i.ctorIdx} =>
      r ⟨j.val,fun he => j.property.ne (congrArg Test.ctorIdx he)⟩
  apply le_trans _ (sections e (fun r => event ((s i).bad (p i (past r))))
    (fun r => h _))
  apply prob_mono
  intro w hw
  simp only [rowEvent, occurs] at hw ⊢
  exact hw

local notation "game" => stage cfg m z x

/-- A discrepancy disappears, a pair agrees at all `k` points, or some round
cancels. Interpolation is tested separately. -/
def lost : (i : Test) → (game i).message → (game i).coins → Prop
  | .copy => both
  | .theta => cancel
  | .equality => erased id
  | .mu => cancel
  | .eta => cancel
  | .masked => wrong
  | .ood => fun t => ambiguous t Subtype.val
  | .affineBatch => projected
  | .kappa => fun t w => cancel t (z w)
  | .fold₀ => fun t => cancel (K := K) (Fold.discrepancy t)
  | .fold₁ => fun t => cancel (K := K) (Fold.discrepancy t)
  | .queries => fun _ _ => False
  | .residual => fun t w => cancel t (z w)
  | .finalBatch => fun t w => cancel t (z w)
  | .finalRounds => erased z

theorem lost_bad (i : Test) (t : (game i).message) (w : (game i).coins) :
    lost cfg m z x i t w → (game i).bad t w := by
  cases i
  all_goals first | exact fun h => h | exact fun h => Or.inr h | exact False.elim

/-- Failure of joint interpolation on the common success set. -/
def miss (a : Batch K (cfg.cols - 1) cfg.L ((I₂ × Fin 4) × Fin 4))
    (u : Fold (I₂ × Fin 4) K cfg.L cfg.dF) (v : Fold I₂ K cfg.L cfg.dF)
    (S : Finset (I₂ × Fin 4)) (g : Coeff K (cfg.cols - 1)) (α β : K)
    (q : Finset (I₂ × Fin 4)) : Prop :=
  q ⊆ S ∧ ∃ (W : (I₂ × Fin 4) × Fin 4 → K) (U : Fin (cfg.cols - 1) → (I₂ × Fin 4) × Fin 4 → K)
      (B : (I₂ × Fin 4) × Fin 4 → K) (V : I₂ × Fin 4 → K) (f : K[X]),
    f.natDegree ≤ cfg.d₂ ∧
    (∀ i, B i = W i + ∑ j, g j * U j i) ∧
    (∀ i, a.line i (rest i g) 1 = U i) ∧
    (∀ i, mix (a.line i (rest i g)) (g i) = B) ∧
    (∀ A, (∀ j, fits x.z cfg.d₂ A (v.channels j)) → fits x.y cfg.d₁ (A ×ˢ univ) V) ∧
    ((∀ j, fits x.y cfg.d₁ S (u.channels j)) → fits x.x cfg.dO (S ×ˢ univ) B) ∧
    (∀ i ∈ S, mix u.channels α i = V i) ∧
    (∀ i ∈ S, mix v.channels β i.1 = f.eval (x.z i.1)) ∧
    ¬ joint x.x cfg.T₀ cfg.dO S W U

omit [Fintype E] [Fintype K] [Fintype I₂] in
theorem split_miss (wf : cfg.WF) (a : Batch K (cfg.cols - 1) cfg.L ((I₂ × Fin 4) × Fin 4))
    (u : Fold (I₂ × Fin 4) K cfg.L cfg.dF) (v : Fold I₂ K cfg.L cfg.dF)
    (S : Finset (I₂ × Fin 4)) (g : Coeff K (cfg.cols - 1)) (α β : K) (q : Finset (I₂ × Fin 4))
    (bad : miss cfg x a u v S g α β q) :
    (S.card ≤ cfg.T₁ - 1 ∧ q ⊆ S) ∨ exceptional x.x cfg.dO cfg.T₀ a g ∨
      ¬ lifts x.y cfg.d₁ cfg.T₁ u.channels α ∨ ¬ lifts x.z cfg.d₂ cfg.T₂ v.channels β := by
  obtain ⟨sub,W,U,B,V,f,hf,eq,dir,at_g,line,circle,t₁,t₂,fail⟩ := bad
  by_cases hs : S.card ≤ cfg.T₁ - 1
  · exact Or.inl ⟨hs,sub⟩
  right
  by_contra! h
  obtain ⟨size,fit⟩ := backwards wf.thresholds.1 wf.thresholds.2 x.y x.z _ _ α β V f hf S
    (by omega) t₁ t₂ h.2.1 h.2.2 line x.x B circle
  exact fail ⟨size, affine x.x _ size W U g B eq (fun i => a.line i (rest i g)) dir at_g
    (fun i => Classical.byContradiction fun hi => h.1 ⟨i,hi⟩) fit⟩

variable (p : Strategy (stage cfg m z x))

def failure : Finset (Tape (stage cfg m z x)) := event fun w : Tape game =>
  (∃ i, lost cfg m z x i (play game p i w) (w i)) ∨
  miss cfg x (play game p .affineBatch w) (play game p .fold₀ w) (play game p .fold₁ w)
    (play game p .queries w) (w .affineBatch) (w .fold₀) (w .fold₁)
    (w .queries : OrderedSample cfg I₂).1.val

theorem accounted (wf : cfg.WF) : failure cfg m z x p ⊆ groups (rowEvent game p) := by
  unfold failure
  refine group_inclusion game p _ ?_
  intro w hw
  rcases hw with ⟨i,h⟩|h
  · exact ⟨i,lost_bad cfg m z x i _ _ h⟩
  rcases split_miss cfg x wf _ _ _ _ _ _ _ _ h with h|h|h|h
  · exact ⟨.queries,h⟩
  · exact ⟨.affineBatch,Or.inl h⟩
  · exact ⟨.fold₀,Or.inl h⟩
  · exact ⟨.fold₁,Or.inl h⟩

/-- The rows of one submission, for any row costs. -/
theorem one_submission {Ω : Type} [Fintype Ω] (D : Test → Finset Ω) (c : Test → ℚ)
    (law : ∀ i, prob (D i) ≤ c i) : prob (groups D) ≤ ∑ i ∈ tests, c i :=
  cover tests D c (fun _ hw => mem_biUnion.mp hw) (fun i _ => law i)

/-- One transcript against any strategy: the failure event has probability
at most `ErrorBound cfg`. -/
theorem transcript (wf : cfg.WF)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) (inj : Function.Injective z) :
    prob (failure cfg m z x p) ≤ ErrorBound cfg :=
  (prob_mono (accounted cfg m z x p wf)).trans
    (one_submission _ cfg.rowCost (fun i => integrate game cfg.rowCost p i
      (local_bound cfg m z x wf p₀ p₁ p₂ len ha hb hc inj i)))

#print axioms sample_nonempty
#print axioms ordered_charge
#print axioms local_bound
#print axioms integrate
#print axioms lost_bad
#print axioms split_miss
#print axioms accounted
#print axioms transcript

end StarkGen
