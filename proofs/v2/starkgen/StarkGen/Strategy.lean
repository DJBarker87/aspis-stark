import StarkGen.StrategyProof

/-! # Final sumcheck and extraction for AIRs satisfying the semantic and copy laws -/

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

theorem strategy_final (wf : cfg.WF) (laws : SumcheckLaws cfg D A bits) :
    FinalTests cfg D A m T w p₀ := by
  refine ⟨laws.evaluation, ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩, ⟨0, ?_⟩, ?_⟩
  · simp (disch := decide) only [msg, play, strategyOf, ite_true, run, before_fill]
    apply short_val
    exact ofFn_deg _
  · simp (disch := decide) only [msg, play, strategyOf, one_ne_zero, ite_false, run, before_fill]
    apply short_val
    exact ofFn_deg _
  · simp (disch := decide) only [msg, play, strategyOf, lastError, run, before_fill]
    apply short_val
    exact linear_deg _ _
  · have ht : 2 ^ (cfg.n - 4) = 2 ^ cfg.f := congrArg (2 ^ ·) wf.rounds.symm
    let u := fun j => (T).final (Fin.cast ht.symm j)
    let v := fun j => lastWeight cfg D A m w (Fin.cast ht.symm j)
    let r := lastPoint cfg D m w
    refine ⟨fun i => (stepsN cfg.f u v r i).val, ?_, fun i => ⟨0, ?_⟩⟩
    · rw [laws.finalEval ht, laws.finalEval ht, ← dot_cast ht.symm]
      exact stepsN_chain cfg.f u v r
    · simp (disch := decide) only [msg, play, strategyOf, dite_eq_left ht, run, before_fill]
      let s := fun j => D.e (prefixAt i (w .finalRounds : Fin cfg.f → E) j)
      change (short (((T).certificate i).val - (stepsN cfg.f u v s i).val) 2).val = _
      rw [short_val ((natDegree_sub_le _ _).trans
        (max_le ((T).certificate i).property (stepsN cfg.f u v s i).property))]
      rw [stepsN_causal cfg.f u v s r i (by
        intro j hj
        simp only [s, r, lastPoint, prefixAt, earlier, dite_eq_left hj]
        rfl)]
      rfl

def firstDirection {c : Config} (wf : c.WF) : Fin (c.cols - 1) :=
  ⟨0, by have := wf.shape.2; omega⟩

theorem identities_of_laws (wf : cfg.WF) (codes : Codes cfg D)
    (len : Fintype.card I₂ = cfg.N₂) (hf : Nat.card E = (2^31-1)^5)
    (laws : AirLaws cfg D A bits layout slots) :
    ∀ r, Identities cfg D A m (run cfg D m P r) r
      (strategyOf cfg D A m bits layout (firstDirection wf) P) bits layout slots := by
  intro r
  exact ⟨strategy_oracles cfg D A m bits layout _ P r,
    strategy_final cfg D A m bits layout _ P r wf (AirLaws.sumchecks cfg D A bits layout slots laws),
    strategy_opening cfg D A m bits layout _ P r wf codes len,
    fun _ _ => endpoint_of_weight cfg D A m r hf laws.oodWeight,
    fun v hv _ => strategy_semantic cfg D A m bits layout _ P r wf codes len
      (AirLaws.sumchecks cfg D A bits layout slots laws) v hv,
    strategy_copy cfg D A m bits layout slots _ P r wf codes len laws⟩

theorem guarantee_ok128_laws (cfg : Config) {I₂ : Type} [Fintype I₂]
    (D : Geometry cfg.withM31 I₂ B E K) (A : Air cfg.withM31 I₂ E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg.withM31 I₂)]
    (scan : Scan I₂)
    (perm : Row cfg.withM31 ≃ Row cfg.withM31) (R : Relation cfg.withM31 B E)
    (P : Prover cfg.withM31 D m) (ok : cfg.withM31.ok128 = true) {bits layout slots}
    (C : Codes cfg.withM31 D) (rows : RowLayout cfg.withM31 D A perm R)
    (laws : AirLaws cfg.withM31 D A bits layout slots)
    (len : Fintype.card I₂ = cfg.N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10) (hm : m.card = 2^31-1) :
    prob (event fun r : Coins cfg.withM31 D m =>
      Unexplained cfg.withM31 D A m (run cfg.withM31 D m P r) r scan perm R) ≤ 1 / 2^128 := by
  have wf := (Config.ok128_sound ok).1
  exact guarantee_ok128 cfg D A m _ scan perm R P ok C rows
    (identities_of_laws cfg.withM31 D A m bits layout slots P wf C len hf laws) len hf hg hm

#print axioms strategy_final
#print axioms identities_of_laws
#print axioms guarantee_ok128_laws
#print guarantee_ok128_laws

end StarkGen.IOP
