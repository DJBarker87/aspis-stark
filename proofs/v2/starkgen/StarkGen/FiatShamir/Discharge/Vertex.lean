import StarkGen.FiatShamir.Discharge.Digits
import StarkGen.Bytecode.DeclaredPayment

open V2.Sound
open V2.Sound.IOP (dual)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge
open Rust

/-- On a Boolean input the sole nonzero coefficient is the inverse
image of the logical row, for every registered permutation. -/
theorem vertex {d : Description} (reg : Registered d) {E : Type} [Field E]
    (s r : StarkGen.IOP.Row (cfgOf d)) :
    openW .identity (bitPt (cfgOf d).n (rowIdx (logicalRows reg s))) (logicalRows reg r) =
      (if r = s then 1 else 0 : E) := by
  have inj : Function.Injective (fun j => rowIdx (logicalRows reg j)) :=
    (Function.LeftInverse.injective (show Function.LeftInverse
      (rowOf (c := cfgOf d)) rowIdx from row_inverse)).comp (logicalRows reg).injective
  unfold openW
  rw [openPt, eq_indicator (row_lt (dim reg.1) _) (row_lt (dim reg.1) _)]
  have e : rowIdx (logicalRows reg r) = rowIdx (logicalRows reg s) ↔ r = s := inj.eq_iff
  simp only [e]

theorem first_digit_vertex {d : Description} (reg : Registered d)
    {B E K I : Type} [Field B] [Field E] [Field K]
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : StarkGen.IOP.Geometry (cfgOf d) I B E K)
    (zk : ZkWeights (cfgOf d) E K) (pts : Fin (cfgOf d).k → E)
    (j : Fin (cfgOf d).claims) (lt : j.val < d.shape.nOpen)
    (cur : d.openingAt j.val = .identity) (t : StarkGen.IOP.Tail (cfgOf d)) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D zk)
    let x := bitPt (cfgOf d).n (rowIdx (logicalRows reg ((t,0),1)))
    dual 0 (dual 1 (A.weight x pts j)) t = 1/16 := by
  have h := lt_of_lt_of_le lt (nOpen_le d)
  simp only [coefficientAir, airOf, h, lt, ite_true, cur, vertex reg, dual,
    Prod.mk.injEq, true_and, zero_mul, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), add_zero]
  norm_num
  simp only [div_eq_mul_inv, one_mul, ← mul_inv_rev]
  norm_num

theorem payment_vertex (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (pts : Fin (cfgOf payD).k → F) :
    let D := StarkGen.Domain.geometry (cfgOf payD) (StarkGen.Domain.depthOf payD payR)
    let A := coefficientAir (logicalRows payR) (airOf payD pub bit ξ D (verifierZk payD))
    dual 0 (dual 1 (A.weight at64 pts ⟨0,by decide⟩)) 0 =
      openingTerm payD (List.ofFn at64) (1,0) (List.replicate 6 0) 1 0 / 16 := by
  intro D A
  have h : rowIdx (logicalRows payR ((0,0),1)) = 64 := by
    rw [logicalRows_apply, show rowIdx (c := cfgOf payD) ((0,0),1) = 1 from rfl,
      payment_coordinate, index_inverse (dim payR.1) (by decide)]
  have hx : at64 = bitPt (cfgOf payD).n (rowIdx (logicalRows payR ((0,0),1))) := by
    rw [h]
    funext i
    fin_cases i <;> rfl
  have e := first_digit_vertex payR pub bit ξ D (verifierZk payD) pts
    ⟨0,by decide⟩ (by decide) rfl 0
  rw [wire_term_one,hx]
  exact e

/-- The first paired position of the compact payment goes the other way
from the example for the current opening. -/
theorem compact_first :
    let a := Declared.placement payR Payment.compact
    a.position ⟨0,by decide⟩ ⟨0,by decide⟩ = rowOf 1 ∧
      (logicalRows payR).symm (a.position ⟨0,by decide⟩ ⟨0,by decide⟩) = rowOf 64 := by
  have h : logicalIndex payD 64 = 1 := one_digit payD 3 (by decide)
  change rowOf (c := cfgOf payD) (logicalIndex payD 64) = rowOf 1 ∧
    (logicalRows payR).symm (rowOf (logicalIndex payD 64)) = rowOf 64
  refine ⟨congrArg rowOf h, ?_⟩
  apply (logicalRows payR).injective
  rw [Equiv.apply_symm_apply, logicalRows_apply, index_inverse (dim payR.1) (by decide)]

#print axioms compact_first
#print axioms vertex
#print axioms first_digit_vertex
#print axioms payment_vertex
end StarkGen.FiatShamir.Discharge
