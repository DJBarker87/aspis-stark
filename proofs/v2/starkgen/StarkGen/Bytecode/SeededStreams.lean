import StarkGen.Bytecode.SeededTapes
import StarkGen.Bytecode.SeededRouting

/-! Each query block is requested precisely when the preceding blocks consumed eight draws apiece and there is room for another block. -/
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


namespace Tapes
variable {x y : X d} {k : ℕ}

theorem flatEq {A B : Type} {f g : A → List B} {l : List A}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.flatMap_cons,h.1,ih h.2]

private theorem findEq {A B : Type} {f g : A → Option B} {l : List A}
    (h : ∀ x ∈ l, f x = g x) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simp only [List.findSome?_cons,h.1,ih h.2]

theorem prefixPoint (p q : BlocksAt) (i r : ℕ) (h : ∀ j < r, p.ood i j = q.ood i j) :
    firstPoint p i r = firstPoint q i r := by
  unfold firstPoint
  apply findEq
  intro j hj
  rw [h j (List.mem_range.mp hj)]

theorem Same.need (a : Same x y k) (lo : rowEnd d ≤ k) :
    let i := (k-rowEnd d)/d.protocol.oodMaxAttempts
    let j := (k-rowEnd d)%d.protocol.oodMaxAttempts
    needPoint d (blocks x) i j ↔ needPoint d (blocks y) i j := by
  intro i j
  have e : i*d.protocol.oodMaxAttempts + j = k-rowEnd d := Routing.decomposed d _
  have pointEq (u r : ℕ) (h : u*d.protocol.oodMaxAttempts+r ≤ k-rowEnd d) :
      firstPoint (blocks x) u r = firstPoint (blocks y) u r := by
    apply prefixPoint
    intro t ht
    exact a.2 _ (by omega)
  unfold needPoint
  rw [pointEq i j e.le]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  have h := Nat.mul_le_mul_right d.protocol.oodMaxAttempts hm
  rw [Nat.succ_mul] at h
  rw [pointEq m _ (by omega)]

theorem Same.points (a : Same x y k) (le : advanceAt d ≤ k) :
    ood d (blocks x) = ood d (blocks y) := by
  unfold ood draws
  congr 1
  apply congrArg collect
  apply List.map_congr_left
  intro i hi
  have h := Nat.mul_le_mul_right d.protocol.oodMaxAttempts (List.mem_range.mp hi)
  rw [Nat.succ_mul] at h
  unfold advanceAt at le
  apply prefixPoint
  intro j hj
  exact a.2 _ (by omega)

def candidates (d : Description) (p : BlocksAt) (n : ℕ) :=
  (List.range n).flatMap fun j => (List.range 8).map fun i => candidate d (p.query j) i

theorem chunks (p : BlocksAt) {i : ℕ} (h : i ≤ d.protocol.queryBlocks) :
    ∃ ys, candidates d p d.protocol.queryBlocks = candidates d p i ++ ys := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  unfold candidates
  rw [hu,List.range_add,List.flatMap_append]
  exact ⟨_,rfl⟩

theorem prefixCount (p : BlocksAt) {i : ℕ} (hi : i < d.protocol.queryBlocks) :
    i < queryCount d (scanQueries d p) ↔
      8*i ≤ ((candidates d p i).foldl (takeOne d) (⟨[],0⟩ : QueryState)).draws := by
  have stable (s : QueryState) (l : List ℕ) (h : done d.protocol s) :
      l.foldl (takeOne d) s = s := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons,show takeOne d s a = s by simp [takeOne,h],ih]
  have scan (s : QueryState) (l t : List ℕ) :
      s.draws+l.length ≤ ((l++t).foldl (takeOne d) s).draws ↔
      s.draws+l.length ≤ (l.foldl (takeOne d) s).draws := by
    induction l generalizing s with
    | nil =>
      simp only [List.nil_append,List.length_nil,Nat.add_zero,List.foldl_nil,le_refl,iff_true]
      induction t generalizing s with
      | nil => exact le_rfl
      | cons v vs ih =>
        exact le_trans (show s.draws ≤ (takeOne d s v).draws by unfold takeOne; split <;> simp)
          (ih _)
    | cons v vs ih =>
      by_cases h : done d.protocol s
      · rw [stable s _ h,stable s _ h]
      · have e : s.draws + (v::vs).length = (takeOne d s v).draws + vs.length := by
          simp [takeOne,h]; omega
        rw [e,List.cons_append,List.foldl_cons,List.foldl_cons,ih]
  have len (l : List ℕ) : (l.flatMap fun j =>
      (List.range 8).map fun t => candidate d (p.query j) t).length = 8*l.length := by
    induction l <;> simp [*,Nat.mul_add,add_comm]
  obtain ⟨t,e⟩ := chunks (d := d) p hi.le
  change i < min d.protocol.queryBlocks
    (((candidates d p d.protocol.queryBlocks).foldl (takeOne d) ⟨[],0⟩).draws / 8 + 1) ↔ _
  have eq := scan ⟨[],0⟩ (candidates d p i) t
  have size : (candidates d p i).length = 8*i := by rw [candidates,len,List.length_range]
  rw [size] at eq
  dsimp only at eq
  rw [e]
  omega

theorem Same.candidates_eq (a : Same x y k) (i : ℕ) (hi : mid d+3+i ≤ k) :
    candidates d (blocks x) i = candidates d (blocks y) i := by
  unfold candidates
  apply flatEq
  intro j hj
  have jlt := List.mem_range.mp hj
  have eq : (blocks x).query j = (blocks y).query j := a.2 _ (by omega)
  rw [eq]

theorem Same.count (a : Same x y k) (i : ℕ) (hi : mid d+3+i ≤ k) :
    i < queryCount d (scanQueries d (blocks x)) ↔ i < queryCount d (scanQueries d (blocks y)) := by
  by_cases h : i < d.protocol.queryBlocks
  · rw [prefixCount _ h,prefixCount _ h,a.candidates_eq i hi]
  · simp [queryCount,h]

theorem Same.queries (a : Same x y k) (le : mid d+rhoAt d ≤ k) :
    scanQueries d (blocks x) = scanQueries d (blocks y) := by
  unfold rhoAt at le
  exact congrArg (fun l : List ℕ => l.foldl (takeOne d) ⟨[],0⟩) (a.candidates_eq _ (by omega))

theorem Same.alpha (a : Same x y k) (i : Fin (cfg).n)
    (h : 2*(d.protocol.nCh+i.val-4) < k) :
    (sample x).alpha i = (sample y).alpha i := congrArg scalar (a.2 _ h)

theorem Same.weights (a : Same x y k) (h : kappaAt d ≤ k) (i : ℕ) (hi : i < (cfg).cols) :
    weight (blocks x) i = weight (blocks y) i := by
  unfold weight
  split
  · rfl
  apply congrArg quad
  unfold kappaAt at h
  exact Prod.ext (a.2 _ (by omega)) (a.2 _ (by omega))

theorem Same.coins (reg : Registered d) (a : Same x y k)
    (le : 2*(d.protocol.nCh-4) ≤ k) :
    challenges x = challenges y ∧ (sample x).eta = (sample y).eta := by
  have e := (rows_at reg).2
  have h (i : ℕ) (hi : i < d.protocol.nCh) :
      scalar ((blocks x).row i) = scalar ((blocks y).row i) := congrArg scalar (a.2 _ (by omega))
  have z (i : Fin (cfg).n) := h (5+i.val) (by have hᵢ : i.val < d.shape.n := i.isLt; omega)
  exact ⟨by dsimp only [challenges]; rw [a.1,h 4 (by omega),h (d.shape.n+5) (by omega),funext z],
    h _ (by omega)⟩

#print axioms Same.need
#print axioms Same.count
#print axioms Same.queries
end Tapes

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
