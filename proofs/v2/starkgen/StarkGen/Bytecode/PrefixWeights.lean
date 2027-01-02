import StarkGen.Bytecode.PrefixDraws

/-! The weights of prefix.rs::Mask::mask_weights, in coefficient order. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {F : Type} [Field F]
local notation "cfg" => cfgOf d
variable (reg : Registered d) (hm : d.masked = true)

include reg hm in
theorem same_position (i a : Fin (cfg).n) (j b : Fin ((cfg).dR+1)) :
    maskIndex d i j = maskIndex d a b ↔ i = a ∧ j = b := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  have e := congrArg (fun r => ((order reg).symm r).val) h
  rw [position reg hm,position reg hm,add_assoc,add_assoc,Nat.add_left_cancel_iff] at e
  have div (u : ℕ) (v : Fin ((cfg).dR+1)) :
      (u*((cfg).dR+1)+v.val) / ((cfg).dR+1) = u := by
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
      Nat.div_eq_of_lt v.isLt,Nat.zero_add]
  have hi : i = a := Fin.ext (by rw [← div i.val j,e,div])
  subst a
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel e)⟩

include reg hm in
theorem weight_selected (x : Fin (cfg).n → F)
    (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :
    (verifierZk d (K := F)).weight x (maskIndex d i j) = x i ^ j.val := by
  simp [verifierZk,hm,prefixZk,same_position reg hm,ite_and]

include hm in
theorem weight_spare (x : Fin (cfg).n → F) (j : Fin (2^(cfg).n))
    (hj : j.val < start cfg) :
    (verifierZk d (K := F)).weight x (order reg j) = 0 := by
  have h (i : Fin (cfg).n) (l : Fin ((cfg).dR+1)) : maskIndex d i l ≠ order reg j := by
    intro e
    have eq := position reg hm i l
    rw [e,Equiv.symm_apply_apply] at eq
    omega
  simp [verifierZk,hm,prefixZk,h]

#print axioms same_position
#print axioms weight_selected
#print axioms weight_spare
end StarkGen.Zk.Prefix
