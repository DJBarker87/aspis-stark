import StarkGen.Bytecode.SeededClaimRows

/-! The two fold polynomials precede their respective challenges. Each certificate round uses the earlier certificate challenges. -/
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

def vec := batched d (batchAt c w v (blocks x) (pre decodeF x))
def dualVec := fun j => (extendAt (material c.reg (sample x) (blocks x)) j,(0:F))
def v1 := fold (vec c w v x) (quad (blocks x).fold0)
def u1 := dual (dualVec c x) (quad (blocks x).fold0)
def v2 := fold (v1 c w v x) (quad (blocks x).fold1)
def u2 := dual (u1 c x) (quad (blocks x).fold1)
def finalWeight := fun j => u2 c x j +
    (scalar (blocks x).lambda * queryWeights (blocks x) (indices x) j,(0:F))

theorem mat_eq (a : Same x y k) (h : kappaAt d < k) : dualVec c x = dualVec c y := by
  obtain ⟨_,_,_,l,_⟩ := Routing.lengths c.reg c.hm
  have aff : affineAt d = advanceAt d + 2 := rfl
  have adv : rowEnd d ≤ advanceAt d := Nat.le_add_right _ _
  have e : (blocks x).kappa = (blocks y).kappa := a.2 _ h
  have alpha := coords x y c.reg a (by omega)
  have pts (i r) := points_eq x y c.reg a (by omega) i (Or.inr (by omega)) r
  have mat : material c.reg (sample x) (blocks x) = material c.reg (sample y) (blocks y) := by
    funext j
    simp only [material,e,alpha,pts]
  funext j
  simp only [dualVec,mat]

theorem fold0_eq (a : Same x y k) (h : kappaAt d+4 ≤ k) :
    (blocks x).fold0 = (blocks y).fold0 :=
  Prod.ext (a.2 _ (by omega)) (a.2 _ (by omega))

theorem fold1_eq (a : Same x y k) (h : mid d+2 ≤ k) :
    (blocks x).fold1 = (blocks y).fold1 :=
  Prod.ext (a.2 _ (by omega)) (a.2 _ (by omega))

theorem first_fold (a : Same x y k) (h : kappaAt d+4 ≤ k) :
    v1 c w v x = v1 c w v y ∧ u1 c x = u1 c y := by
  unfold v1 u1 vec
  rw [batch_eq c w v x a (by omega),mat_eq c x y a (by omega),fold0_eq x y a h]
  exact ⟨rfl,rfl⟩

theorem second_fold (a : Same x y k) (h : mid d+2 ≤ k) :
    v2 c w v x = v2 c w v y ∧ u2 c x = u2 c y := by
  have midEq : mid d = kappaAt d+5 := rfl
  obtain ⟨e,f⟩ := first_fold c w v x y a (by omega)
  unfold v2 u2
  rw [e,f,fold1_eq x y a h]
  exact ⟨rfl,rfl⟩

theorem poly0 (a : Same x y k) (h : kappaAt d < k) :
    polyBytes (produce c w x v) 0 = polyBytes (produce c w y v) 0 := by
  rw [produced,produced]
  change (List.ofFn (roundWire (2^(cfg).n) (vec c w v x) (dualVec c x))).flatMap putG =
    (List.ofFn (roundWire (2^(cfg).n) (vec c w v y) (dualVec c y))).flatMap putG
  unfold vec
  rw [batch_eq c w v x a h.le,mat_eq c x y a h]

theorem poly1 (a : Same x y k) (h : mid d ≤ k) :
    polyBytes (produce c w x v) 1 = polyBytes (produce c w y v) 1 := by
  rw [produced,produced]
  have midEq : mid d = kappaAt d+5 := rfl
  obtain ⟨e,f⟩ := first_fold c w v x y a (by omega)
  change (List.ofFn (roundWire (2^(cfg).n/4) (v1 c w v x) (u1 c x))).flatMap putG =
    (List.ofFn (roundWire (2^(cfg).n/4) (v1 c w v y) (u1 c y))).flatMap putG
  rw [e,f]

theorem final_bytes (a : Same x y k) (h : mid d+2 ≤ k) :
    finalBytes (produce c w x v) = finalBytes (produce c w y v) := by
  rw [produced,produced]
  let enc := fun f : Vector => (List.ofFn fun i : Fin (2^(cfg).n/16) => f i.val).flatMap putG
  exact congrArg enc (second_fold c w v x y a h).1

theorem at_round (p t : BlocksAt) (u : Vector) (i : ℕ)
    (h : ∀ j < i, p.cert j = t.cert j) : atRound p u i = atRound t u i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [atRound,atRound,ih (fun j hj => h j (by omega)),h i (by omega)]

theorem cert_eq (a : Same x y k) (i : Fin ((cfg).n-4)) (h : mid d+rhoAt d+4+2*i.val ≤ k) :
    certBytes (produce c w x v) i = certBytes (produce c w y v) i := by
  obtain ⟨e,f⟩ := second_fold c w v x y a (by omega)
  have hr : (blocks x).rho = (blocks y).rho := a.2 _ (by omega)
  have hl : (blocks x).lambda = (blocks y).lambda := a.2 _ (by omega)
  have idx : indices x = indices y := by unfold indices; rw [a.queries (by omega)]
  have fe : finalWeight c x = finalWeight c y := by
    funext j
    simp only [finalWeight,queryWeights,idx,f,hr,hl]
  have prev (u : Vector) := at_round (blocks x) (blocks y) u i.val
    (fun j hj => a.2 _ (by omega))
  rw [produced,produced]
  let enc := fun (p : BlocksAt) (u t : Vector) =>
    (List.ofFn (certificate p (2^(cfg).n/16) u t i.val)).flatMap putG
  change enc (blocks x) (v2 c w v x) (finalWeight c x) =
    enc (blocks y) (v2 c w v y) (finalWeight c y)
  simp only [enc,e,fe]
  apply congrArg (List.flatMap putG)
  apply congrArg List.ofFn
  funext j
  simp only [certificate,prev]

#print axioms poly0
#print axioms poly1
#print axioms cert_eq
end Parts

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
