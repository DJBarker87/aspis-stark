import StarkGen.Bytecode.SeededParts

/-! Semantic openings use only the row challenges. Out-of-domain openings also use the selected points. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Parts
open Tapes
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x y : X d) {k : ℕ}

theorem coords (reg : Registered d) (a : Same x y k) (h : rowEnd d ≤ k) :
    (sample x).alpha = (sample y).alpha := by
  funext i
  have hi : i.val < d.shape.n := i.isLt
  have := (rows_at reg).2
  unfold rowEnd at h
  exact a.alpha i (by omega)

theorem points_eq (reg : Registered d) (a : Same x y k) (h : rowEnd d ≤ k)
    (i : Fin ((cfg).openings-1+(cfg).k)) (hi : i.val < d.shape.nOpen ∨ advanceAt d ≤ k)
    (r : IOP.Row cfg) :
    pointWeight reg (sample x) i r = pointWeight reg (sample y) i r := by
  unfold pointWeight
  rw [coords x y reg a h]
  split
  · rfl
  next no =>
    have eq : (sample x).ood = (sample y).ood := by
      simp only [sample,sampleAt,drawAt,a.points (hi.resolve_left no)]
    rw [eq]

def Value (d : Description) (i : ℕ) (b : Obs (cfgOf d) F) :=
  if i = d.shape.nOpen then b.2 else extendAt b.1.1 (if i < d.shape.nOpen then i else i-1)

theorem value_eq (a : Same x y k) (h : rowEnd d ≤ k) (i : ℕ)
    (hi : i ≤ d.shape.nOpen ∨ advanceAt d ≤ k) (f : Column cfg F) :
    Value d i (observations c.reg (sample x) f) =
      Value d i (observations c.reg (sample y) f) := by
  simp only [Value,observations,LinearMap.coe_mk,AddHom.coe_mk,coords x y c.reg a h]
  split
  · rfl
  generalize hj : (if i < d.shape.nOpen then i else i-1) = j
  unfold extendAt
  split
  · apply Finset.sum_congr rfl
    intro r _
    rw [points_eq x y c.reg a h _ (by dsimp; split at hj <;> omega)]
  · rfl

def fullCol (a : Ordinary cfg M F) (u z mask : Column cfg F) (i : ℕ) : Column cfg F :=
  if h : i < (cfg).base then liftBase (a.1 ⟨i,h⟩) else
    let j := i-(cfg).base
    if h : j < (cfg).cols-(cfg).base-3 then a.2 ⟨j,h⟩
    else if j = (cfg).cols-(cfg).base-3 then u
    else if j = (cfg).cols-(cfg).base-2 then z else mask

theorem at_eq (i j : ℕ) : SourceModel.atPoint (produce c w x v) i j =
    Value d i (observations c.reg (sample x)
      (fullCol (d := d) (data c w v (pre decodeF x)) (basis c v).2.1
        (basis c v).2.2 (mask c v) j)) := by
  rw [produced]
  change Value d i (col _ _) = _
  unfold col fullCol
  dsimp only
  split
  next h =>
    have eq := (tape c.reg (sample x)).compatible ((data c w v (pre decodeF x)).1 ⟨j,h⟩)
    have e := congrArg (Value d i) eq.symm
    exact e
  unfold SourceModel.ext
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem claim_eq (a : Same x y k) (h : rowEnd d ≤ k) (i j : ℕ)
    (hi : i ≤ d.shape.nOpen ∨ advanceAt d ≤ k) :
    SourceModel.atPoint (produce c w x v) i j = SourceModel.atPoint (produce c w y v) i j := by
  rw [at_eq,at_eq,a.1,value_eq c x y a h i hi]

theorem claims_eq (a : Same x y k) (h : rowEnd d ≤ k) :
    claims (produce c w x v) = claims (produce c w y v) := by
  unfold claims
  apply flatEq
  intro i hi
  have e : i < d.shape.nOpen + (if d.protocol.zk then 1 else 0) := List.mem_range.mp hi
  have all (j : ℕ) := claim_eq c w v x y a h i j (Or.inl (by split at e <;> omega))
  simp only [rowBytes,all]

theorem ood_eq (a : Same x y k) (h : advanceAt d ≤ k) :
    oodBytes (produce c w x v) = oodBytes (produce c w y v) := by
  have all (i j : ℕ) := claim_eq c w v x y a
    (le_trans (Nat.le_add_right _ _) h) i j (Or.inr h)
  simp only [oodBytes,rowBytes,all]

#print axioms claims_eq
#print axioms ood_eq
end Parts

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
