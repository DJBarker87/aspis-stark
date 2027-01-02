import StarkGen.Bytecode.SeededDigits
import Mathlib.LinearAlgebra.Matrix.Block

/-! The 5 by 5 mask restriction of minors.rs at α₀ = 2 + X. In
the power basis the coefficients above the diagonal vanish, and the
coefficient on the diagonal is one. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Minors
open V2.Sound (M F quintic degree_f)
open scoped Classical V2.Sound.Concrete
open Finset

private theorem nz : quintic ≠ 0 := fun h => by simpa [h] using degree_f
private def basis : Module.Basis (Fin 5) M F :=
  (AdjoinRoot.powerBasis nz).basis.reindex (finCongr
    (show (AdjoinRoot.powerBasis nz).dim = 5 by rw [AdjoinRoot.powerBasis_dim,degree_f]))

local notation "X₀" => AdjoinRoot.root quintic

private theorem power (i j : Fin 5) :
    basis.equivFun (X₀ ^ i.val) j = if i = j then 1 else 0 := by
  have e : basis i = X₀ ^ i.val := by
    rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,AdjoinRoot.powerBasis_gen]
    rfl
  rw [← e,Module.Basis.equivFun_self]

theorem mask_entry (i j : Fin 5) (h : i ≤ j) :
    Seeded.coordinates (((2:F)+X₀)^i.val) j = if i = j then 1 else 0 := by
  change basis.equivFun _ _ = _
  rw [add_comm,add_pow,sum_range_succ]
  have zero : (∑ k ∈ range i.val,
      basis.equivFun (X₀ ^ k * (2:F)^(i.val-k) * (i.val.choose k : F)) j) = 0 := by
    apply sum_eq_zero
    intro k hk
    let t : Fin 5 := ⟨k,lt_trans (mem_range.mp hk) i.isLt⟩
    have ne : t ≠ j := ne_of_lt (lt_of_lt_of_le (show t < i from mem_range.mp hk) h)
    have e : X₀ ^ k * (2:F)^(i.val-k) * (i.val.choose k : F) =
        (2^(i.val-k) * i.val.choose k : ℕ) • (X₀ ^ t.val) := by
      rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ (X₀ ^ t.val),mul_assoc]
    rw [e,map_nsmul,Pi.smul_apply,power,ite_eq_right ne,smul_zero]
  rw [map_add,Pi.add_apply,map_sum,Finset.sum_apply,zero,zero_add]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,power]

def maskResidual : Matrix (Fin 5) (Fin 5) M :=
  Matrix.of fun i j => Seeded.coordinates (((2:F)+X₀)^i.val) j

theorem mask_det : maskResidual.det = 1 := by
  have tri : maskResidual.IsLowerTriangular := by
    intro i j h
    have lt : i < j := h
    exact (mask_entry i j lt.le).trans (ite_eq_right (ne_of_lt lt))
  rw [Matrix.det_of_isLowerTriangular _ tri]
  exact prod_eq_one fun i _ => (mask_entry i i le_rfl).trans (ite_eq_left rfl)

#print axioms mask_entry
#print axioms mask_det
end StarkGen.Zk.Prefix.Minors
