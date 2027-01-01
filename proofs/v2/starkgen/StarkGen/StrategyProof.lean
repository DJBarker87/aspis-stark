import StarkGen.StrategyDefs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # The strategy on an arbitrary prover history
The prefix lemma compares the inputs of the prover, including the two
round-by-round messages. The polynomials below are recorded before their
evaluation points are drawn. -/

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot Block Recorded productPoly)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
noncomputable section
namespace StarkGen.IOP

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
variable (cfg : Config) [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)] [Fintype E] [Fintype K]
variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)
  (slots : LogUpSlots cfg) (j₀ : Fin (cfg.cols - 1)) (P : Prover cfg D m) (w : Coins cfg D m)

local notation "S" => Game cfg D m
local notation "T" => run cfg D m P w
local notation "p₀" => strategyOf cfg D A m bits layout j₀ P
local notation "W" => word cfg D T

theorem before_fill (i j : Test) (h : i.ctorIdx ≤ j.ctorIdx) :
    before S i (fill cfg D m j (before S j w)) = before S i w := by
  funext k
  simp only [before, fill, dite_eq_left (lt_of_lt_of_le k.property h)]

theorem word_fill (j : Test) (h : Test.theta.ctorIdx ≤ j.ctorIdx) :
    word cfg D (run cfg D m P (fill cfg D m j (before S j w))) = W := by
  funext x c
  simp only [word, run, before_fill cfg D m w .theta j h]

theorem product_degree {J : Type} [Fintype J] (u v : Block J K) :
    (productPoly u v).natDegree ≤ 6 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact ofFn_deg _

theorem strategy_oracles : Oracles cfg D m T w p₀ := by
  refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp (disch := decide) only [msg, play, strategyOf, support, left, right, rightValue,
      U, Vchan, run, before_fill]
    rfl
  · simp (disch := decide) only [msg, play, strategyOf, U, run, before_fill]
    rfl
  · simp (disch := decide) only [msg, play, strategyOf, Vchan, run, before_fill]
  · simp (disch := decide) only [msg, play, strategyOf, word_fill, direction, one_ne_zero, ite_false]
  · simp (disch := decide) only [msg, play, strategyOf, word_fill]
    exact along cfg (fun i j => D.e (W i j)) j (γ cfg D m w)

theorem strategy_opening (wf : cfg.WF) (codes : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂) :
    OpeningTests cfg D A m T w p₀ := by
  have pick := cands_spec cfg D wf codes len W
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j,rfl⟩ := pick v hv
    apply testDirection cfg j₀ _ _ _ (0,j)
    simp (disch := decide) only [msg, play, strategyOf, word_fill, ite_true]
  · intro v hv _
    obtain ⟨j,rfl⟩ := pick v hv
    apply testDirection cfg j₀ _ _ _ (1,j)
    simp (disch := decide) only [msg, play, strategyOf, one_ne_zero, ite_false, run, before_fill]
    rfl
  · intro v hv _
    obtain ⟨j,rfl⟩ := pick v hv
    refine ⟨j, ?_⟩
    simp (disch := decide) only [msg, play, strategyOf, claimPoly, run, before_fill]
    apply short_val
    exact (natDegree_sub_le _ _).trans (max_le (ofFn_deg _) (ofFn_deg _))
  · intro v hv _
    obtain ⟨j,rfl⟩ := pick v hv
    refine ⟨j, ?_⟩
    simp (disch := decide) only [msg, play, strategyOf, firstError, run, before_fill]
    apply short_val
    exact (natDegree_sub_le _ _).trans (max_le (T).first.property
      ((product_degree (J := Mid cfg) _ _).trans wf.foldDegree))
  · intro v hv _
    obtain ⟨j,rfl⟩ := pick v hv
    refine ⟨j, ?_⟩
    simp (disch := decide) only [msg, play, strategyOf, secondError, run, before_fill]
    apply short_val
    exact (natDegree_sub_le _ _).trans (max_le (T).second.property
      ((product_degree (J := Tail cfg) _ _).trans wf.foldDegree))
  · intro v hv
    simp (disch := decide) only [msg, play, strategyOf, word_fill]
    exact oodList_spec cfg D wf codes len W v hv

theorem strategy_semantic (wf : cfg.WF) (codes : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂)
    (laws : SumcheckLaws cfg D A bits) (v : Tuple cfg E) (hv : listed cfg D T v) :
    SemanticTests cfg D A m T w p₀ bits v := by
  obtain ⟨j,rfl⟩ := cands_spec cfg D wf codes len W v hv
  let v := cands cfg D W j
  refine ⟨?_, fun i => ?_, ⟨j, ?_⟩, ⟨j, ?_⟩, fun _ => rfl, j, ?_⟩
  · apply checks_single _ (fun _ => ofFn_deg _) _ j
    simp (disch := decide) only [msg, play, strategyOf, word_fill]
    rfl
  · rw [← erasePrefix (table cfg D A m w bits v) (w .equality) i]
    apply checks_single _ (fun _ => linear_deg _ _) _ j
    simp (disch := decide) only [msg, play, strategyOf, word_fill]
    rfl
  · simp (disch := decide) only [msg, play, strategyOf, word_fill]
    apply short_val
    exact ofFn_deg _
  · simp (disch := decide) only [msg, play, strategyOf, totalError, run, before_fill]
    apply short_val
    exact linear_deg _ _
  · have two : (2 : E) ≠ 0 := by
      intro e
      have h : (2 : K) = 0 := by simpa only [map_ofNat, map_zero] using congrArg D.e e
      exact codes.four (by rw [show (4:K) = 2*2 by ring, h, zero_mul])
    have spec := semF_spec cfg D A bits laws (data cfg D v)
      (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)
    have chain := partialChain two spec.degree (w .masked)
    rw [spec.total, spec.terminal (w .masked) (points cfg D m w)] at chain
    simp (disch := decide) only [msg, play, strategyOf, word_fill]
    exact chain

theorem strategy_copy (wf : cfg.WF) (codes : Codes cfg D) (len : Fintype.card I₂ = cfg.N₂)
    (laws : AirLaws cfg D A bits layout slots) : CopyTests cfg D A m T w p₀ layout slots := by
  refine ⟨laws.char, laws.links, ?_, ?_⟩
  · intro u hu
    obtain ⟨j,rfl⟩ := pcands_spec cfg D wf codes len (fun i k => D.b (P.base i k)) u hu
    intro L h
    exact ⟨h.choose, h.choose_spec, j, Links.chosen _ (laws.linkDegree _) h,
      Links.chosen _ (laws.linkDegree _) h⟩
  · intro v _ _
    have ht : trace cfg D v = baseOf cfg (data cfg D v) := by
      funext j
      rw [baseOf_eq cfg _ j (lt_trans j.isLt wf.base_lt)]
      exact funext (trace_eq cfg D v j _)
    simp only [ht]
    exact laws.logUp _ _

theorem endpoint_of_weight (hf : Nat.card E = (2^31-1)^5)
    (weight : ∀ x pts (i : Fin cfg.k), A.weight x pts (slot cfg i) = oodWeight cfg D (pts i))
    {v : Tuple cfg E} (code : InCode cfg D v) : EndpointLaw cfg D A m w v := by
  intro j i
  unfold trueAnswers forms
  rw [weight (w .masked) (points cfg D m w) i]
  apply clearedEndpoint cfg D code
  apply pow_ne_zero
  intro h
  have hc : Fintype.card E % 4 = 3 := by
    rw [← Nat.card_eq_fintype_card, hf]
    exact (show 2^31-1 ≡ 3 [MOD 4] by decide).pow 5 |>.trans (by decide : 3^5 ≡ 3 [MOD 4])
  exact FiniteField.isSquare_neg_one_iff.mp ⟨points cfg D m w i, by rw [← sq]; linear_combination -h⟩ hc

#print axioms strategy_oracles
#print axioms strategy_opening
#print axioms strategy_semantic
#print axioms strategy_copy
#print axioms endpoint_of_weight

end StarkGen.IOP
