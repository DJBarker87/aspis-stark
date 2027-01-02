import StarkGen.Bytecode.SeededFilled

/-! Convert the arrays written by prefix.rs for the table-free examples
into the arguments of Prefix.messages. Free base entries are overwritten,
even when the supplied witness has nonzero entries there. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Arrays
open Bytecode V2.ZK
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

variable {d : Description} (reg : Registered d) (hm : d.masked = true)
local notation "cfg" => cfgOf d
abbrev Col (d : Description) := Column (cfgOf d) F

def unpack (D : Col d) : Mask cfg F × Spare cfg F :=
  ((fun i => D (maskIndex d i 0), fun i j => D (maskIndex d i j.succ)),
    fun j => D (order reg ⟨j.val, lt_of_lt_of_le j.isLt (Nat.sub_le ..)⟩))

def pack (z : Mask cfg F × Spare cfg F) : Col d :=
  writeSpare reg z.2 + writeMask reg z.1

include hm in
theorem unpack_pack (z : Mask cfg F × Spare cfg F) :
    unpack reg (pack reg z) = z := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    simp only [unpack,pack,Pi.add_apply,spare_zero reg hm,mask_write reg hm,zero_add]
    rfl
  · funext i j
    simp only [unpack,pack,Pi.add_apply,spare_zero reg hm,mask_write reg hm,zero_add]
    rfl
  · funext j
    have lt : j.val < start cfg := j.isLt
    simp only [unpack,pack,Pi.add_apply,writeSpare,LinearMap.coe_mk,AddHom.coe_mk,
      writeMask,Equiv.symm_apply_apply,dite_eq_left lt,not_le_of_gt lt,false_and,dite_eq_right,
      not_false_eq_true,add_zero]

include reg in
theorem row_card : Fintype.card (IOP.Row cfg) = 2^(cfg).n :=
  (Fintype.card_congr (order reg)).symm.trans (Fintype.card_fin _)

include hm in
theorem pack_bijective : Function.Bijective (pack reg) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨Function.LeftInverse.injective (unpack_pack reg hm),?_⟩
  have bound := (reserved reg hm).2.2
  simp only [Mask,Coeff,Masks,Spare,Col,Column,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,row_card reg,← pow_mul,← pow_add]
  congr 1
  rw [Nat.mul_add,Nat.mul_one] at bound ⊢
  rw [Nat.mul_comm (cfg).dR]
  omega

def splitD (reg : Registered d) (hm : d.masked = true) :
    Col d ≃ Mask cfg F × Spare cfg F :=
  (Equiv.ofBijective (pack reg) (pack_bijective reg hm)).symm

theorem splitD_apply (D : Col d) : splitD reg hm D = unpack reg D := by
  obtain ⟨z,rfl⟩ := (pack_bijective reg hm).surjective D
  rw [unpack_pack reg hm]
  exact (Equiv.ofBijective (pack reg) (pack_bijective reg hm)).symm_apply_apply z

include hm in
theorem restore (D : Col d) (a : Draw cfg M F) :
    (tape reg a).maskCol (unpack reg D).1 (unpack reg D).2 = D := by
  change pack reg (unpack reg D) = D
  rw [← splitD_apply reg hm]
  exact (Equiv.ofBijective (pack reg) (pack_bijective reg hm)).apply_symm_apply D

variable (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfgOf d).cols = (cfgOf d).base+3)

def positionOf (r : IOP.Row cfg) : Fin 1024 :=
  ⟨rowIdx r, by have h := row_lt (show 4 ≤ (cfg).n by omega) r; rw [size] at h; exact h⟩

def triple (v : Fin 3072 → F) : Col d × Col d × Col d :=
  (fun r => v ⟨(positionOf size r).val, by omega⟩,
   fun r => v ⟨1024+(positionOf size r).val, by omega⟩,
   fun r => v ⟨2048+(positionOf size r).val, by omega⟩)

include reg in
theorem triple_bijective : Function.Bijective (triple size) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    have hit (i : ℕ) (hi : i < 1024) : ∃ r : IOP.Row cfg, (positionOf size r).val = i :=
      ⟨rowOf i,index_inverse (by omega) (by rw [size]; exact hi)⟩
    funext i
    by_cases a : i.val < 1024
    · obtain ⟨r,h⟩ := hit _ a
      have v := congrFun (congrArg Prod.fst e) r
      simp only [triple] at v
      exact (congrArg x (Fin.ext h.symm)).trans (v.trans (congrArg y (Fin.ext h)))
    by_cases b : i.val < 2048
    · obtain ⟨r,h⟩ := hit (i.val-1024) (by omega)
      have v := congrFun (congrArg (fun z => z.2.1) e) r
      simp only [triple] at v
      have eq : i = (⟨1024+(positionOf size r).val,by omega⟩ : Fin 3072) :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg x eq).trans (v.trans (congrArg y eq.symm))
    · obtain ⟨r,h⟩ := hit (i.val-2048) (by omega)
      have v := congrFun (congrArg (fun z => z.2.2) e) r
      simp only [triple] at v
      have eq : i = (⟨2048+(positionOf size r).val,by omega⟩ : Fin 3072) :=
        Fin.ext (by dsimp only; omega)
      exact (congrArg x eq).trans (v.trans (congrArg y eq.symm))
  · simp only [Col,Column,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      row_card reg,size,← pow_add]
    <;> rfl

def baseIndex (i : Bases cfg) (r : FreeIndex d) : Fin ((cfg).base*511) :=
  ⟨i.val*511 + (rowIdx r.val-513), by
    have lt := (positionOf size r.val).isLt
    change rowIdx r.val < 1024 at lt
    omega⟩

variable (w : IOP.Witness (cfgOf d) M)

def pads (v : Fin ((cfg).base*511) → M) : Pads d M F :=
  (fun i r => v (baseIndex size i r) - w i r.val, 0)

theorem overwrite (v : Fin ((cfg).base*511) → M) (i : Bases cfg) (r : IOP.Row cfg) :
    (fill (w,0) (pads size w v)).1 i r =
      if h : freeRow d (rowIdx r) then v (baseIndex size i ⟨r,h⟩) else w i r := by
  simp only [fill,Pi.add_apply,free,LinearMap.coe_mk,AddHom.coe_mk,pads]
  split <;> simp

set_option synthInstance.maxSize 512
include cols layout next in
theorem pads_bijective : Function.Bijective (pads size w) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    funext j
    let i : Bases cfg := ⟨j.val/511,by omega⟩
    have top : 2^(cfg).n = 1024 := by rw [size]; rfl
    have dim : 4 ≤ (cfg).n := by omega
    let r : FreeIndex d := ⟨rowOf (513+j.val%511),by
      rw [free_interval layout,next,index_inverse dim (by omega)]
      simp⟩
    have eq : baseIndex size i r = j := by
      apply Fin.ext
      change j.val/511*511 + (rowIdx (rowOf (513+j.val%511) : IOP.Row cfg)-513) = j.val
      rw [index_inverse dim (by omega)]
      omega
    have a := congrFun (congrFun (congrArg Prod.fst e) i) r
    simp only [pads,eq,sub_left_inj] at a
    exact a
  · have z : (cfg).cols-(cfg).base-3 = 0 := by omega
    simp only [Pads,Bases,Helpers,Free,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,free_count size layout next,z,pow_zero,mul_one,← pow_mul,
      Nat.mul_comm 511]

#print axioms splitD_apply
#print axioms restore
#print axioms triple_bijective
#print axioms overwrite
#print axioms pads_bijective
end StarkGen.Zk.Prefix.Seeded.Arrays
