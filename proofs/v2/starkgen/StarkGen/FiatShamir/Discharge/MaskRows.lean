import StarkGen.FiatShamir.Discharge.MaskDot

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open StarkGen.Domain Finset
open V2.Sound.IOP (dual)

def boundaryValue (suffix : Option Declared.Layout) (j : ℕ) : F :=
  match suffix with
  | none => 0
  | some a => if Declared.boundaryBit a j then 1 else 0

variable (d : Description) (suffix : Option Declared.Layout)
local notation "c" => cfgOf d

def maskRow (x : Fin (cfgOf d).n → F) (κ : F) (j : ℕ) : F :=
  boundaryValue suffix j + ∑ i, ∑ l : Fin ((cfgOf d).dR+1),
    if maskPosition d suffix i.val l.val = j then κ^(1+d.shape.nOpen) * (x i)^l.val else 0

def ActiveMask : Prop :=
  match suffix with | none => d.masked = true | some a => Declared.Accepted d a

variable (reg : Registered d) (valid : ActiveMask d suffix)
include reg valid

theorem mask_row (x : Fin (cfgOf d).n → F) (κ : F) (r : StarkGen.IOP.Row c) :
    let zk := weightsFor d reg suffix
    toG (maskRow d suffix x κ (rowIdx r)) =
      zk.inactive (logicalRows reg r) +
      toG (zk.weight x (logicalRows reg r)) * toG (κ^(1+d.shape.nOpen)) := by
  intro zk
  have boundary : toG (boundaryValue suffix (rowIdx r)) = zk.inactive (logicalRows reg r) := by
    unfold zk
    cases suffix with
    | none =>
      have on : d.masked = true := valid
      simp [boundaryValue,weightsFor,verifierZk,on,prefixZk]
    | some a =>
      simp [boundaryValue,weightsFor,declaredZk,declared_boundary,apply_ite toG]
  rw [maskRow,map_add,boundary,← map_mul,add_right_inj]
  apply congrArg toG
  rw [show zk.weight x (logicalRows reg r) = _ from mask_at reg suffix valid x r]
  simp only [sum_mul,ite_mul,zero_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    split <;> first | rfl | exact mul_comm _ _

theorem mask_matrix (x : Fin (cfgOf d).n → F) (κ : F) (r : Fin (cfgOf d).f → F)
    (u v : Fin 4) :
    let eq := (equalityTables (List.ofFn r)).1
    (∑ k ∈ range eq.length, maskRow d suffix x κ (16*k+4*v.val+u.val) * eq.getD k 0) =
      maskMatrix d suffix (List.ofFn x) eq κ u v := by
  intro eq
  have bound (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
      maskPosition d suffix i.val l.val < eq.length*16 := by
    have len : eq.length*16 = 2^(cfgOf d).n := by
      rw [rows_pow (dim reg.1)]
      exact congrArg (· * 16) (equality_length r)
    rw [len]
    cases suffix with
    | none => exact builtin_lt reg valid i l
    | some a => exact declared_lt (a := a) valid i l
  simp only [maskRow,add_mul,sum_add_distrib,sum_mul,maskMatrix]
  congr 1
  · cases suffix with
    | none => simp [boundaryValue]
    | some a => simp [boundaryValue,ite_mul]
  · rw [sum_comm,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun l _ => ?_
    rw [mask_digit u v _ eq (bound i l)]
    simp [List.getD,show i.val < (cfgOf d).n from i.isLt]

#print axioms mask_row
#print axioms mask_matrix
end StarkGen.FiatShamir.Discharge.Rust
