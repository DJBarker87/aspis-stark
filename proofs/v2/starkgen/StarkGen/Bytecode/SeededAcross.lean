import StarkGen.Bytecode.SeededHistory

/-! Fix the random table once, outside the campaign. Only the cache
interpreter draws fresh independent answer vectors for each attempt. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Shared
variable {m n q : ℕ} {S H B Z : Type}
  (R : Finset Bytes) (s : Schedule m)
  (c : H → Lazy.Circuit Bytes S H B Z radix n m q)
local instance : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)

def real (f : Oracle) (i : H) :=
  experiment fun w => observe (c i) (once s (c i).toProgram f w) f

def transition (p : Past × H) : PMF (Past × H) :=
  experiment fun w =>
    let z := logAfter p.1.2 (c p.2) s w
    let r := session (c p.2) z.1
    experiment fun v =>
      let u := walkLog r ((c p.2).start z.1) z.2 q v
      (r.finish u.1).map fun j => (save u.2,j)

theorem persistent_campaign
    (first : covered R (batch s).toProgram)
    (second : ∀ i, covered R (c i).toProgram)
    (space : ∀ i, reserved s (c i).toProgram)
    (suffix : ∀ i y u, (session (c i) y).ask u ∈ R)
    (Q : ℕ) (p : Past) (i : H) :
    ((uniformOfFintype (Table R)).bind fun t =>
      campaign (real s c (complete R (store p) t)) Q i) =
      (campaign (transition s c) Q (p,i)).map Prod.snd := by
  induction Q generalizing p i with
  | zero => simp [campaign,PMF.map]
  | succ Q ih =>
    let k := fun y f => (observe (c i) y f).bind (campaign (real s c f) Q)
    simp only [campaign,real,experiment,PMF.bind_bind]
    refine (persistent R p.2 s (c i).toProgram first (second i) (space i) k).trans ?_
    rw [PMF.map_bind]
    unfold transition experiment
    rw [PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext w
    let z := logAfter p.2 (c i) s w
    let r := session (c i) z.1
    let start := (c i).start z.1
    let after := fun u f => (r.finish u).bind (campaign (real s c f) Q)
    refine (walk_eq R r start z.2 (suffix i z.1) after q le_rfl).trans ?_
    unfold experiment
    rw [PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext v
    let u := walkLog r start z.2 q v
    have fin : finite u.2 := by
      apply finite_walk
      apply finite_resume
      unfold expanded
      rw [← resumed_initial]
      exact finite_resume _ _ _ (finite_initial _) _
    dsimp only
    rw [PMF.bind_map]
    unfold after
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext j
    have eq := ih (save u.2) j
    rw [restore _ fin] at eq
    exact eq

/-- One finite domain suffices for every horizon when the caller and
observer have finite state. It includes all byte strings that either
program or the observer can request on any input. -/
def keys (g : Lazy.Program Bytes radix m) : Finset Bytes :=
  Finset.univ.image fun p : Fin m × Words m => (g.input p.1 p.2).getD []

theorem contains (g : Lazy.Program Bytes radix m) : covered (keys g) g := by
  intro i y j h
  exact Finset.mem_image.mpr ⟨(i,y),Finset.mem_univ _,by simp [h]⟩

theorem domain [Fintype H] [Fintype S] :
    ∃ D : Finset Bytes, covered D (batch s).toProgram ∧
      (∀ i, covered D (c i).toProgram) ∧
      ∀ i y u, (session (c i) y).ask u ∈ D := by
  let A := keys (batch s).toProgram
  let B := Finset.univ.biUnion fun i => keys (c i).toProgram
  let C := Finset.univ.image fun p : H × Words m × S => (session (c p.1) p.2.1).ask p.2.2
  refine ⟨A ∪ (B ∪ C),?_,?_,?_⟩
  · exact fun i y j e => Finset.mem_union_left _ (contains _ i y j e)
  · intro i j y k h
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,contains _ j y k h⟩))
  · intro i y u
    exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i,y,u),Finset.mem_univ _,rfl⟩))

#print axioms domain
#print axioms transition
#print axioms persistent_campaign
end Shared
end StarkGen.Zk.Prefix.Seeded
