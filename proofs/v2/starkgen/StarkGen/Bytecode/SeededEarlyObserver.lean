import StarkGen.Bytecode.SeededExceptional
import StarkGen.Bytecode.SeededRequests

/-! A guarded return hides the entire tape. Failed and successful attempts use the same caller query function. -/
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


namespace Requests
open Future Shared
variable {I K S H : Type} [Field K] {a : ℕ}
  (c : Context d I K) (w : H → IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (r : H → Caller S H) (q : ℕ)
  (reject : H → X d → Bool)

def flagged (j : H) (x : X d) := reject j x = true ∧
  ¬ good c.bit c.D (checkedPlan c.reg c.sc c.hm) (w j) (read c.reg x)

def actual := actualAt c.reg c.hm c.bit c.D c.sc w (fun j => observer (q := q) c (r j))
  (fun _ => read c.reg) (fun j => failed d (r j)) reject

def earlyBuild := builderAt (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc w h
  (actual c w r q reject) (fun _ => read c.reg) (fun j => failed d (r j))

def early := circuits (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc w h
  (actual c w r q reject) (fun _ => read c.reg) (fun j => failed d (r j))
  (fun j => run c (w j)) (layout d)

local notation "cs" => early c w h r q reject
local notation "buildAt" => earlyBuild c w h r q reject

theorem onTape (j : H) (b : Blocks d (R d)) :
    Layouts.view (buildAt j) b =
      if flagged c w reject j b.2 then failed d (r j)
      else observer (q := q) c (r j) b.2 (output c (w j) b) := by
  have frame : ((read c.reg b.2).map fun s =>
      {s with z := {s.z with copy := pre decodeF b.2}}) = read c.reg b.2 := by
    simp only [read]; split <;> rfl
  rw [← reader c (r j) (w j) b h q j]
  unfold Layouts.view earlyBuild build builderAt display
  dsimp only
  generalize collect ((List.take (NB d) (consume decodeF (cells d) b.1 []).reverse).map
    (Option.map fun y => coordinates y 0)) = a₁
  generalize collect (List.drop (NB d) (consume decodeF (cells d) b.1 []).reverse) = a₂
  cases a₁ <;> cases a₂ <;> simp only [ite_self]
  by_cases e : flagged c w reject j b.2
  · rw [ite_eq_left e]
    unfold flagged at e
    simp only [actual,actualAt,checkedRender,frame,ite_eq_left e]
  · rw [ite_eq_right e]
    unfold flagged at e
    simp only [actual,actualAt,checkedRender,frame,ite_eq_right e]
    rfl

theorem asks (j : H) (y : Words (m d)) (u : S) :
    (session (cs j) y).ask u = (session (system c w h r q j) y).ask u := by
  let b := (layout d y).1
  change (Layouts.view (buildAt j) b).ask u =
    (Layouts.view (build c (r j) (w j) h q j) b).ask u
  rw [onTape,reader]
  split
  · cases output c (w j) b <;> rfl
  · rfl

def localRule (j : H) (b : Blocks d (R d)) (p : Agreement c (w j) b) :
    Collision.Local (cs j) b (m d) := by
  apply Future.Format.localLaw (run c (w j)) (layout d) (Layouts.view (buildAt j))
    b (cs j).observe (fun _ => rfl)
  refine ⟨instruction c (w j) b,issued c (w j) b,pairs c (w j) b p.fan,?_⟩
  intro i
  rw [onTape]
  split
  · simp [failed]
  · have e := (records c (w j) b (r j) h q j p).listed i
    rw [reader] at e
    exact e

#print axioms onTape
#print axioms localRule
end Requests

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
