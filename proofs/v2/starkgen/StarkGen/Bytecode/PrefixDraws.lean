import StarkGen.Bytecode.PrefixTape

/-! Reindex the prover's independent uniform D cells. Base and helper
padding is written by replacement in prefix.rs and by addition in fill. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset V2.ZK
open scoped Classical
variable {d : Description} {F : Type} [Field F]
local notation "cfg" => cfgOf d

def joinD (reg : Registered d) (ms : Mask cfg F × Spare cfg F) :=
  writeSpare reg ms.2 + writeMask reg ms.1

theorem read_spare (reg : Registered d) (m : Mask cfg F) (s : Spare cfg F)
    (i : Fin (2^(cfg).n-(cfg).n*((cfg).dR+1))) :
    joinD reg (m,s) (order reg ⟨i.val,lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩) = s i := by
  have h : i.val < start cfg := i.isLt
  simp [joinD,writeSpare,writeMask,h,not_le.mpr h]

theorem join_bijective [Fintype F] (reg : Registered d) (hm : d.masked = true) :
    Function.Bijective (joinD (F := F) reg) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨m,s⟩ ⟨m',s'⟩ h
    have atMask (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :=
      congrFun h (maskIndex d i j)
    simp only [joinD,Pi.add_apply,spare_zero reg hm,mask_write reg hm,zero_add] at atMask
    refine Prod.ext (Prod.ext (funext fun i => atMask i 0)
      (funext fun i => funext fun j => atMask i j.succ)) ?_
    change s = s'
    funext i
    rw [← read_spare reg m s i,h,read_spare]
  · have rows : Fintype.card (IOP.Row cfg) = 2^(cfg).n := by
      rw [← Fintype.card_congr (order reg),Fintype.card_fin]
    simp only [Mask,Coeff,Masks,Spare,Column,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      rows,← pow_mul,← pow_add]
    congr 1
    have le := (reserved reg hm).2.2
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (cfg).n] at le ⊢
    omega

theorem uniform_D [Fintype F] (reg : Registered d) (hm : d.masked = true)
    {Y : Type} (k : Column cfg F → PMF Y) :
    (uniformOfFintype (Mask cfg F)).bind (fun m =>
      (uniformOfFintype (Spare cfg F)).bind (fun s => k (joinD reg (m,s)))) =
    (uniformOfFintype (Column cfg F)).bind k :=
  (uniform_prod_bind (fun ms => k (joinD reg ms))).trans
    (bind_uniform_equiv (Equiv.ofBijective _ (join_bijective reg hm)) k)

def overwrite (a : Column cfg F) (p : Free d F) (r : IOP.Row cfg) :=
  if h : freeRow d (rowIdx r) then p ⟨r,h⟩ else a r

def old (d : Description) (a : Column (cfgOf d) F) : Free d F := fun i => a i.val

theorem replace_free (a : Column cfg F) (p : Free d F) :
    overwrite a (p + old d a) = free d F p + a := by
  funext r
  simp only [overwrite,free,Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk,old]
  split
  · rfl
  · rw [zero_add]

theorem uniform_overwrite [Fintype F] (a : Column cfg F) {Y : Type} (k : Column cfg F → PMF Y) :
    (uniformOfFintype (Free d F)).bind (fun p => k (overwrite a p)) =
      (uniformOfFintype (Free d F)).bind (fun p => k (free d F p + a)) := by
  rw [← bind_uniform_equiv (Equiv.addRight (old d a)) (fun p => k (overwrite a p))]
  simp only [Equiv.coe_addRight,replace_free]

#print axioms join_bijective
#print axioms uniform_D
#print axioms uniform_overwrite
end StarkGen.Zk.Prefix
