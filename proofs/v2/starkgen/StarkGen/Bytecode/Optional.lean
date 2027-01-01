import StarkGen.Bytecode.Protocol
import StarkGen.Bytecode.Fingerprint

/-! The original IOP.core needs a LogUp slot even for an empty link type.
Here we split at its last step. All the extraction and event bounds are
unchanged. This can be removed when IOPCore has an optional copy test. -/
open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair ChecksRow allZero)

set_option linter.unusedSectionVars false
noncomputable section

namespace StarkGen.IOP

variable {B E K : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)

structure ScopedTests : Prop where
  oracles : Oracles cfg D m T w p
  final : FinalTests cfg D A m T w p
  opening : OpeningTests cfg D A m T w p
  endpoint : ∀ v, listed cfg D T v → InCode cfg D v → EndpointLaw cfg D A m w v
  semantic : ∀ v, listed cfg D T v → InCode cfg D v → SemanticTests cfg D A m T w p bits v
  copy : cfg.links = 0 ∨ ∃ slots, CopyTests cfg D A m T w p layout slots

attribute [-instance] Fintype.decidablePiFintype in
/-- Model theorem: an accepting tape outside `modelFailure` has a solution. -/
theorem core_scoped (wf : cfg.WF) (C : Codes cfg D) (laws : ScopedTests cfg D A m T w p bits layout)
    (acc : Accept cfg D A m T w) (outside : w ∉ modelFailure cfg D m p) :
    ∃ v, Solution cfg D A m T w v := by
  have safe := safe_of_outside cfg D m w p outside
  have hit := sampled cfg D A m T w p laws.oracles laws.final safe acc
  have enough : Enough cfg D m w p := by
    by_contra hn
    apply outside
    unfold modelFailure
    rw [mem_union]
    right
    rw [occurs]
    exact ⟨hit, hn⟩
  obtain ⟨c, b⟩ := recover cfg D m T w p wf C laws.oracles enough
  obtain ⟨v, hv, ag, eq⟩ := liftColumns cfg D m T w p wf C laws.oracles enough b
  have size : cfg.d₁ < Fintype.card (Line₁ I₂) :=
    lt_of_lt_of_le wf.d₁_lt (b.size.trans (card_le_univ _))
  obtain ⟨hc, rfl⟩ := circle_member cfg D A m T w p C laws.opening safe size hv eq
  have correct := bindClaims cfg D A m T w p C laws.opening laws.final safe acc hv hc b
  have pin : Pins cfg D m T w v := by
    have ep := laws.endpoint v hv hc
    unfold EndpointLaw at ep
    rw [actual_answers cfg D A m T w correct] at ep
    exact ep
  have rows := constraints cfg D A m T w p safe acc (laws.semantic v hv hc) correct
  refine ⟨v, hv, hc, ag, b, base_descent cfg D T wf C hv, pin,
    fun u hu pu => uniquePin cfg D A m T w p laws.opening safe hu hv pu pin, correct, rows,
    ?_⟩
  rcases laws.copy with h | ⟨slots, tests⟩
  · intro i
    exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt h))
  · exact copy_links cfg D A m T w p wf tests safe hv hc rows

variable (scan : Scan I₂) (perm : Row cfg ≃ Row cfg) (R : Relation cfg B E)

theorem inclusion_scoped (wf : cfg.WF) {bits layout} (C : Codes cfg D)
    (rows : RowLayout cfg D A perm R)
    (laws : ScopedTests cfg D A m T w p bits layout)
    (bad : Unexplained cfg D A m T w scan perm R) : w ∈ modelFailure cfg D m p := by
  by_contra h
  obtain ⟨v, hv⟩ := core_scoped cfg D A m T w p bits layout wf C laws bad.1 h
  obtain ⟨a, ha⟩ := extract_solution cfg D A m T w scan perm R wf C rows hv
  exact bad.2 ⟨v, a, hv, ha⟩

attribute [local irreducible] modelFailure

theorem guarantee_scoped (P : Prover cfg D m) (wf : cfg.WF) {bits layout}
    (C : Codes cfg D) (rows : RowLayout cfg D A perm R)
    (laws : ∀ r, ScopedTests cfg D A m (run cfg D m P r) r p bits layout)
    (p₀ : Prox K cfg.N₀ cfg.dO cfg.T₀ 1 cfg.K₀) (p₁ : Prox K cfg.N₁ cfg.d₁ cfg.T₁ 3 cfg.K₁)
    (p₂ : Prox K cfg.N₂ cfg.d₂ cfg.T₂ 3 cfg.K₂) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) :
    prob (event fun r : Coins cfg D m =>
      Unexplained cfg D A m (run cfg D m P r) r scan perm R) ≤ ErrorBound cfg :=
  (bind_event (fun r => Unexplained cfg D A m (run cfg D m P r) r scan perm R)
    (modelFailure cfg D m p)
    (fun r => inclusion_scoped cfg D A m (run cfg D m P r) r p scan perm R wf C rows (laws r))).trans
    (model_bound cfg D m p wf p₀ p₁ p₂ len ha hb hc)

#print axioms core_scoped
#print axioms guarantee_scoped
end StarkGen.IOP
