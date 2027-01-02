import StarkGen.Bytecode.SeededExecute

/-! The proof bytes use the roots, queried salts and the merged siblings.
Replay retains all internal label values. A hidden salt still blocks its leaf request. -/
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

open Future.Format
variable (x : X d)

def queried (b : Tree) (i : Fin (cfg).q) := if b = 2 then indices x i/4 else indices x i

def used (j : ℕ) : Prop :=
  3*leaves d ≤ j ∨ (∃ b, j = top d b) ∨ (∃ b, j ∈ slot (indices x) b) ∨
  (∃ b i, j = saltIndex (leaves d) b (queried x b i)) ∨
  (∃ b i k, k ≤ depth d b ∧ j = nodeIndex (leaves d) b k (queried x b i/2^k))

def hide (j : Fin (n d)) : Bool := decide (¬ used x j.val)

def expose (u : Words (n d)) : Visible (n d) radix :=
  fun i => if hide x i then none else some (u i)

def compact (u : Words (n d)) : Words (labels (leaves d)) := fun i => extendAt u i.val

def observed (v : Visible (n d) radix) := compact (d := d) (Future.Format.fill v)

variable (u : Words (n d))

theorem getVisible (i : ℕ) (yes : used x i) :
    digest (observed (d := d) (expose x u)) i = digest (compact (d := d) u) i := by
  unfold digest observed compact extendAt
  split
  · dsimp only
    split
    · simp [Future.Format.fill,expose,hide,yes]
    · rfl
  · rfl

theorem samePack (b : Tree) :
    pack (observed (d := d) (expose x u)) (slot (indices x) b) (cap d b) =
    pack (compact (d := d) u) (slot (indices x) b) (cap d b) := by
  have eq (is : List ℕ) (h : ∀ j ∈ is, used x j) :
      (is.flatMap fun j => word (digest (observed (d := d) (expose x u)) j)) =
      (is.flatMap fun j => word (digest (compact (d := d) u) j)) := by
    induction is with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,getVisible x u a (h _ (by simp)),
        ih (fun j hj => h j (by simp [hj]))]
  rw [pack,pack,eq _ (fun j hj => Or.inr (Or.inr (Or.inl ⟨b,hj⟩)))]

theorem sameOpening (v : Msg d) :
    openingBytes v (indices x) (observed (d := d) (expose x u)) =
    openingBytes v (indices x) (compact (d := d) u) := by
  funext i
  have a (b : Tree) := getVisible x u (saltIndex (leaves d) b (queried x b i))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨b,i,rfl⟩))))
  have h := a 0
  have k := a 1
  have g := a 2
  norm_num [queried] at h k g
  simp only [openingBytes,h,k,g]

theorem sameProof (h : Binding) (v : Msg d) :
    proof h v (indices x) (observed (d := d) (expose x u)) =
      proof h v (indices x) (compact (d := d) u) := by
  have r (b : Tree) : root (observed (d := d) (expose x u)) b = root (compact (d := d) u) b :=
    getVisible x u (top d b) (Or.inr (Or.inl ⟨b,rfl⟩))
  simp only [proof,r,samePack x u,sameOpening x u]

theorem sameReport (h : Binding) (v : Clock.Report d) :
    report h (indices x) (observed (d := d) (expose x u)) v =
      report h (indices x) (compact (d := d) u) v := by
  cases v <;> simp only [report,sameProof x u]

#print axioms sameProof
#print axioms sameReport
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
