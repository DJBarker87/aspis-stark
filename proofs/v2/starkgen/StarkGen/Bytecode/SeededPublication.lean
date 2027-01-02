import StarkGen.Bytecode.SeededWrapper

/-! Relate the stopping tests to the serialized outcome. A slot overflow
precedes geometry checking. Queries always fit the committed domain. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

variable (x : X d) (u : Words (labels (leaves d)))

theorem query_range (i : Fin (cfg).q) : indices x i < leaves d := by
  let good := fun s : QueryState => ∀ j ∈ s.accepted, j < leaves d
  have ok (s : QueryState) (a : ℕ) (ha : a < leaves d) (hs : good s) :
      good (takeOne d s a) := by
    unfold takeOne
    split
    · exact hs
    intro j hj
    dsimp only at hj
    split at hj
    · exact hs _ hj
    · rcases List.mem_append.mp hj with e|e
      · exact hs _ e
      · simpa [List.mem_singleton.mp e] using ha
  have go (ls : List ℕ) (s : QueryState) (hs : good s)
      (ha : ∀ a ∈ ls, a < leaves d) : good (ls.foldl (takeOne d) s) := by
    induction ls generalizing s with
    | nil => exact hs
    | cons a ls ih =>
      exact ih _ (ok _ _ (ha _ (by simp)) hs) (fun j hj => ha _ (List.mem_cons_of_mem _ hj))
  have pos : 0 < leaves d := Nat.two_pow_pos _
  have all : good (scanQueries d (blocks x)) := by
    apply go
    · simp [good]
    intro a ha
    obtain ⟨j,_,e⟩ := List.mem_flatMap.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
    exact Nat.mod_lt _ pos
  unfold indices List.getD
  cases h : (scanQueries d (blocks x)).accepted[i.val]? with
  | none => exact pos
  | some j => exact all _ (List.mem_of_getElem? h)

theorem fits (h : Binding) (v : Msg d) :
    (proof h v (indices x) u).isSome ↔ room x := by
  let f := fun b => pack u (slot (indices x) b) (cap d b)
  have ok (ls : List Tree) :
      (ls.mapM f).isSome ↔ ∀ b ∈ ls, (slot (indices x) b).length ≤ cap d b := by
    induction ls with
    | nil => simp
    | cons b ls ih =>
      rw [List.mapM_cons]
      have a : (f b).isSome ↔ (slot (indices x) b).length ≤ cap d b := by
        unfold f pack
        split <;> simp [*]
      cases he : f b <;> cases hl : ls.mapM f <;> simp [he,hl] at a ih ⊢ <;> first | tauto | exact fun e => (not_lt_of_ge e a).elim
  have e := ok (List.finRange 3)
  simp only [List.mem_finRange,forall_const] at e
  unfold proof
  dsimp only [f] at e
  cases h' : (List.finRange 3).mapM (fun b => pack u (slot (indices x) b) (cap d b)) <;>
    rw [h'] at e <;> exact e

variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
  (z : Input d)

theorem release (bs : Bytes) :
    report c.header (indices x) u (some (produce c w x z)) = .ok bs ↔
    room x ∧ geometry x ∧ proof c.header (produce c w x z) (indices x) u = some bs := by
  have h := fits x u c.header (produce c w x z)
  have eq : (∃ i j, (produce c w x z).inverses i j = 0) ↔ ¬geometry x := by
    unfold geometry
    push Not
    rfl
  rw [report]
  split
  next e => simp [e]
  next v e =>
    rw [e] at h
    have a : room x := h.mp rfl
    split
    next no => simp [e,a,eq.mp no]
    next ok => simp [e,a,not_not.mp (mt eq.mpr ok)]

theorem overflow :
    report c.header (indices x) u (some (produce c w x z)) = .error .slot ↔ ¬room x := by
  have h := fits x u c.header (produce c w x z)
  rw [report]
  split
  next e => rw [e] at h; simp at h; simp [h]
  next v e =>
    rw [e] at h
    have a : room x := h.mp rfl
    split <;> simp [a]

#print axioms query_range
#print axioms fits
#print axioms release
#print axioms overflow
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
