import StarkGen.FiatShamir.Discharge.MaskRows

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open StarkGen.Domain Finset
open V2.Sound.IOP (dual)

open StarkGen.IOP Polynomial

private theorem combined_change (cfg : StarkGen.Config) (u v : Fin cfg.claims → G)
    (j : Fin cfg.claims) (h : ∀ i, i ≠ j → u i = v i) (z : v j = 0) (a b : G) :
    (combined cfg u a).eval b = (combined cfg v 0).eval b + (a + u j * b^(j.val+1)) := by
  have diff : (∑ i, u i * b^(i.val+1)) - (∑ i, v i * b^(i.val+1)) = u j * b^(j.val+1) := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ j)]
    · rw [z,zero_mul,sub_zero]
    · intro i _ ne
      rw [h i ne,sub_self]
  simp only [combined,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [Fin.sum_univ_succ,eval_monomial,
    Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,mul_one,Fin.val_succ,zero_add]
  rw [← diff]
  ring

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

theorem mask_change (suffix : Option Declared.Layout) (valid : ActiveMask d suffix)
    (zk : d.protocol.zk = true) (w : Coins c D₀ excluded)
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) :
    let A := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (weightsFor d reg suffix))
    let B := coefficientAir (logicalRows reg) (airOf d pub bit ξ D₀ (withoutMask d))
    weights c D₀ A excluded w = fun i => weights c D₀ B excluded w i +
      toG (maskRow d suffix (w .masked) (w .kappa) (rowIdx i)) := by
  intro A B
  have hn : (cfgOf d).openings = d.shape.nOpen+1 := by
    change d.shape.nOpen + (if d.protocol.zk then 1 else 0) = _
    rw [ite_eq_left zk]
  let j : Fin (cfgOf d).claims := ⟨d.shape.nOpen,by unfold StarkGen.Config.claims; omega⟩
  have jl : j.val < (cfgOf d).openings := by change d.shape.nOpen < _; omega
  have je : j.val = d.shape.nOpen := rfl
  funext i
  let W := fun (T : Air c I F G) (k : Fin (cfgOf d).claims) =>
    T.weight (w .masked) (points c D₀ excluded w) k i
  have same (k : Fin (cfgOf d).claims) (ne : k ≠ j) : W A k = W B k := by
    have kn : k.val ≠ d.shape.nOpen := fun h => ne (Fin.ext h)
    by_cases lt : k.val < d.shape.nOpen
    · simp only [W,A,B,coefficientAir,airOf,lt,ite_true]
    · have no : ¬ k.val < (cfgOf d).openings := by omega
      simp only [W,A,B,coefficientAir,airOf,lt,no,ite_false,dite_false]
  have zero : W B j = 0 := by
    simp only [W,B,coefficientAir,airOf,jl,ite_true,dite_true,withoutMask,map_zero]
    simp [je]
  have mask : W A j = toG ((weightsFor d reg suffix).weight (w .masked) (logicalRows reg i)) := by
    have no : ¬ j.val < d.shape.nOpen := by omega
    simp only [W,A,coefficientAir,airOf,jl,no,ite_false,ite_true,dite_true]
    rfl
  change (combined c (W A) (A.inactive i)).eval (toG (w .kappa)) =
    (combined c (W B) 0).eval (toG (w .kappa)) + _
  rw [combined_change c _ _ j same zero,mask,je]
  erw [mask_row d suffix reg valid (w .masked) (w .kappa) i,
    Nat.add_comm 1 d.shape.nOpen,map_pow]
  rfl

#print axioms mask_change
end StarkGen.FiatShamir.Discharge.Rust
