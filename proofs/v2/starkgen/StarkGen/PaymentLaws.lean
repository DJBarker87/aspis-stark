import StarkGen.Strategy
import StarkGen.V2IOPBridge
import P8.Total
import P6.Copy
import Geom.Codes

/-! # The original 133-link payment AIR
The semantic and copy laws here quantify over every trace, including
traces that never occur as decoded prover messages. -/

open Finset Polynomial V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (inactive)
noncomputable section
namespace StarkGen.Payment
open IOP.AtV2
set_option maxRecDepth 4096
attribute [local irreducible] maskTotal copyLane perm inactive

variable (s : Statement) (D : V2.Sound.IOP.Geometry M F G)
local notation "A" => airOf (completeAir s D)

private theorem opening_claims (t : Trace F) (x : Point) (u : Fin 3 → F) :
    IOP.claimsAt v2 (geo D) A t x u = openedAt t x := by
  funext b c
  change Fin 4 at b
  change Col at c
  unfold IOP.claimsAt
  rw [← Function.leftInverse_invFun D.e.injective (openedAt t x b c)]
  apply congrArg (Function.invFun D.e)
  simp only [geo, airOf, openedAt, map_sum, map_mul, dot, completeAir, pointWeights,
    pts]
  apply sum_congr rfl
  intro i _
  rw [ite_eq_left (show (Fin.castLE (IOP.openings_le v2) b).val < 4 from b.isLt)]
  rfl

private def combinedRows (t : Trace F) (z : Challenges F) (θ : F) (b : Bits) :=
  (ofFn 33 (rows s z t (booleanRows b))).eval θ

private theorem row_total (t : Trace F) (z : Challenges F) (θ : F) (y : Point) :
    ∑ b, rowTerm s t z θ y (bitPoint b) =
      StarkGen.contract y (combinedRows s t z θ) 10 (fun _ => false) := by
  rw [StarkGen.V2.contract_eq y (combinedRows s t z θ) 10, interpolation, ← Equiv.sum_comp bitOrder, ← Equiv.sum_comp bitOrder
    (fun b => (∏ i, ((1-y i)*(1-bitPoint b i)+y i*bitPoint b i)) * combinedRows s t z θ b)]
  apply sum_congr rfl
  intro r _
  have h := funext (rowIdentity s t r z)
  change rowTerm _ _ _ _ _ (cubePt r) = _
  rw [rowTerm, h, combinedRows, show booleanRows (bitOrder r) = rowOrder r by simp [booleanRows]]
  rfl

private theorem helpers (t : Trace F) (μ a : F) :
    (ofFn 5 (Fin.cons a (sums t))).eval μ = a + ∑ b, helperTerm t μ (bitPoint b) := by
  rw [helperSum]
  simp [ofFn_eq_sum_monomial, eval_monomial, Fin.sum_univ_succ]
  ring

theorem semantics (t : Trace F) (z : Challenges F) (θ : F) (y : Point) (μ η : F) :
    IOP.SemLaw v2 (geo D) A booleanRows t z θ y μ η (summand s t z θ y μ η) := by
  refine ⟨fun x u => ?_, ?_, fun r i => ?_⟩
  · rw [opening_claims s D t x u]
    rfl
  · change ∑ b, (openedAt t (bitPoint b) 3 29 + η *
        (rowTerm s t z θ y (bitPoint b) + helperTerm t μ (bitPoint b))) =
      maskTotal t + (ofFn 5 (Fin.cons (StarkGen.contract y (combinedRows s t z θ)
        10 (fun _ => false)) (sums t))).eval μ * η
    rw [sum_add_distrib, maskSum, ← mul_sum, sum_add_distrib, row_total, helpers, mul_comm η]
  · obtain ⟨f, hf⟩ := individual s t z θ y μ η r i
    exact ⟨f.val, f.property, hf⟩

private theorem base_eq (t : Trace F) : IOP.baseOf v2 t = V2.Sound.IOP.Payment.base t := by
  funext j
  rw [IOP.baseOf_eq v2 t j (by have : j.val < 27 := j.isLt; show j.val < 30; omega)]
  rfl

private theorem balances (t : Trace F) (z : Challenges F) :
    IOP.LogUpLaw v2 A t z (linksOf (links s (IOP.baseOf v2 t))) z.1 (31 : Fin 33) (0 : Fin 4) (1 : Fin 4) ∧
    IOP.LogUpLaw v2 A t z (linksOf (links s (IOP.baseOf v2 t))) z.2 (32 : Fin 33) (2 : Fin 4) (3 : Fin 4) := by
  rw [base_eq]
  let L := links s (V2.Sound.IOP.Payment.base t)
  constructor
  · intro zero h
    change (L.numerator z.1.1).eval z.1.2 = (L.reduced z.1.1).eval z.1.2 * (sums t 0 - sums t 1)
    rw [quotient L z.1 h]
    apply congrArg (_ * ·)
    have e : sums t 0 - sums t 1 =
        ∑ i, cut (t 27) i := by
      simp only [sums,show (0 : Fin 4).val % 2 = 0 by decide,
        show (1 : Fin 4).val % 2 ≠ 0 by decide,show (0 : Fin 4).val < 2 by decide,
        show (1 : Fin 4).val < 2 by decide,true_or,false_or,ite_true]
      exact activeSum _
    rw [e]
    refine (summed s (V2.Sound.IOP.Payment.base t) z.1 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [airOf,completeAir,rows,hi,Bool.false_eq_true,
      ite_false,show (31 : Fin 33).val = 31 by decide,ite_true] at b
    exact b
  · intro zero h
    change (L.numerator z.2.1).eval z.2.2 = (L.reduced z.2.1).eval z.2.2 * (sums t 2 - sums t 3)
    rw [quotient L z.2 h]
    apply congrArg (_ * ·)
    have e : sums t 2 - sums t 3 =
        ∑ i, cut (t 28) i := by
      simp only [sums,show (2 : Fin 4).val % 2 = 0 by decide,
        show (3 : Fin 4).val % 2 ≠ 0 by decide,show ¬ (2 : Fin 4).val < 2 by decide,
        show ¬ (3 : Fin 4).val < 2 by decide,true_or,false_or,ite_true,ite_false]
      exact activeSum _
    rw [e]
    refine (summed s (V2.Sound.IOP.Payment.base t) z.2 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [airOf,completeAir,rows,show ¬ (32 : Fin 33).val < 31 by decide,hi,Bool.false_eq_true,
      ite_false,show (32 : Fin 33).val ≠ 31 by decide] at b
    exact b

theorem laws : IOP.AirLaws v2 (geo D) A booleanRows
    (fun t => linksOf (links s t)) slotsV2 where
  evaluation v i := (basisDot D.last (D.nodes.z i) v).symm
  finalEval _ _ _ := rfl
  oodWeight := by
    intro x u i
    change Fin 3 at i
    fin_cases i <;> rfl
  semantic t z θ y μ η := ⟨_, semantics s D t z θ y μ η⟩
  char := characteristic
  links := copy_identity s (completeAir s D)
  linkDegree t i := ⟨(link_degree i t (edge i).src).trans (widths i).1,
    (link_degree i t (edge i).dst).trans (widths i).2⟩
  logUp := balances s D

#print axioms semantics
#print axioms balances
#print axioms laws

end StarkGen.Payment
