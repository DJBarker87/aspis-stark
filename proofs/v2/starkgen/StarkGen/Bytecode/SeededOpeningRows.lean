import StarkGen.Bytecode.SeededFoldRows

/-! Guard, geometry, queried values and final transcript rows at the point of use. -/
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

theorem sample_eq (reg : Registered d) (hm : d.masked = true) (a : Same x y k)
    (h : mid d+rhoAt d ≤ k) : sample x = sample y := by
  have adv : advanceAt d < mid d := by unfold mid kappaAt affineAt; omega
  have rk : rowEnd d ≤ advanceAt d := Nat.le_add_right _ _
  have r := (rows_at reg).2
  have alpha := coords x y reg a (by omega)
  have eta := (a.coins reg (by unfold rowEnd at rk; omega)).2
  have col := (Prefix.reserved reg hm).1
  have wk : kappaAt d ≤ k := by unfold mid at h; omega
  have hb (i : Bases cfg) := a.weights wk i.val (by have := i.isLt; omega)
  have he (i : Helpers cfg) := a.weights wk ((cfg).base+i.val) (by have := i.isLt; omega)
  have hd := a.weights wk ((cfg).cols-1) (by omega)
  have hu := a.weights wk ((cfg).cols-3) (by omega)
  have hv := a.weights wk ((cfg).cols-2) (by omega)
  simp only [sample,sampleAt,drawAt,a.queries h,a.points (by omega),hb,he,hd,hu,hv] at alpha eta ⊢
  rw [alpha,eta]

theorem decisions (reg : Registered d) (hm : d.masked = true) (a : Same x y k)
    (h : mid d+rhoAt d ≤ k) :
    (ready x ↔ ready y) ∧ (continueAt reg x ↔ continueAt reg y) := by
  have adv : advanceAt d < mid d := by unfold mid kappaAt affineAt; omega
  have idx : indices x = indices y := by unfold indices; rw [a.queries h]
  simp only [continueAt,ready,room,geometry,idx,a.queries h,a.points (by omega),
    sample_eq x y reg hm a h,iff_self,and_self]

theorem claim_sum (a : Same x y k) (h : mid d ≤ k) :
    claim (blocks x) (produce c w x v) = claim (blocks y) (produce c w y v) := by
  have span : advanceAt d < kappaAt d ∧ kappaAt d < mid d := by
    unfold mid kappaAt affineAt; omega
  have e : scalar (blocks x).kappa = scalar (blocks y).kappa := congrArg scalar (a.2 _ (by omega))
  unfold claim
  rw [e]
  apply congrArg ((0,0) + ·)
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro j hj
  have adv : rowEnd d ≤ advanceAt d := Nat.le_add_right _ _
  rw [claim_eq c w v x y a (by omega) i j (Or.inr (by omega)),
    a.weights (by omega) j (Finset.mem_range.mp hj)]

theorem row_eq (a : Same x y k) (h : mid d+rhoAt d < k) :
    row49 (blocks x) (produce c w x v) = row49 (blocks y) (produce c w y v) := by
  have m : mid d = kappaAt d+5 := rfl
  have r : 4 ≤ rhoAt d := Nat.le_add_right _ _
  have idx : indices x = indices y := by unfold indices; rw [a.queries h.le]
  obtain ⟨f,g⟩ := first_fold c w v x y a (by omega)
  have rho : (blocks x).rho = (blocks y).rho := a.2 _ h
  have pol (i : Fin 2) :
      (produce c w x v).folds.polys i = (produce c w y v).folds.polys i := by
    rw [produced,produced]
    let p := fun x => if i = 0 then roundWire (2^(cfg).n) (vec c w v x) (dualVec c x)
      else roundWire (2^(cfg).n/4) (v1 c w v x) (u1 c x)
    change p x = p y
    simp only [p,f,g,vec,batch_eq c w v x a (by omega),mat_eq c x y a (by omega)]
  have op : (produce c w x v).folds.opened = (produce c w y v).folds.opened := by
    rw [produced,produced]
    change (fun i => opened d (v1 c w v x) (indices x i)) =
      fun i => opened d (v1 c w v y) (indices y i)
    rw [idx,f]
  have inv : (produce c w x v).inverses = (produce c w y v).inverses :=
    congrArg (fun z : Fin (cfg).q → ℕ => fun i => hints d (z i)) idx
  simp only [row49,lineValue,pol,op,inv,rho,claim_sum c w v x y a (by omega),
    fold0_eq x y a (by omega),fold1_eq x y a (by omega)]

theorem late (a : Same x y k) (j : ℕ) (h : mid d+rhoAt d+j ≤ k) :
    let row := if j < 2 then 35 else 48+j/2
    openingPayload (blocks x) (produce c w x v) row =
      openingPayload (blocks y) (produce c w y v) row := by
  dsimp only
  split
  · simp only [openingPayload,show ¬50 ≤ 35 by decide,false_and,dite_false]
  by_cases e : 48+j/2 = 49
  · rw [e]; simp only [openingPayload,row_eq c w v x y a (by omega)]
  have eq : 48+j/2 = 50+(j/2-2) := by omega
  rw [eq]
  simp only [Nat.add_comm 50, openingPayload]
  split
  next hi => exact cert_eq c w v x y a ⟨_,hi.2⟩ (by dsimp; omega)
  · rfl

#print axioms decisions
#print axioms row_eq
#print axioms late
end Parts

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
