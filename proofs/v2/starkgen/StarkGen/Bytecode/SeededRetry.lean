import StarkGen.Bytecode.SeededFresh

/-! The checked wrapper stops on success and non-Guard errors. Its
independent version is an eight-step campaign with absorbing outcomes. -/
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

open Fresh
variable {V : Type}
abbrev Retry (V : Type) := Digest → Option V → PMF (Option V)
variable (step : Retry V) (dup : V)

def advance (s : Digest) (a : Option V) :=
  match a with
  | none => step s none
  | some v => PMF.pure (some v)

def sequence : List Digest → Option V → PMF (Option V)
  | [],a => PMF.pure a
  | s::ss,a => (advance step s a).bind (sequence ss)

def checked : List Digest → List Digest → Option V → PMF (Option V)
  | [],_,a => PMF.pure a
  | _::_,_,some v => PMF.pure (some v)
  | s::ss,seen,none =>
    if s ∈ seen then PMF.pure (some dup)
    else (step s none).bind (checked ss (s::seen))

theorem absorbs (ss : List Digest) (v : V) : sequence step ss (some v) = PMF.pure (some v) := by
  induction ss <;> simp [sequence,advance, *]

theorem unique (ss seen : List Digest) (nd : ss.Nodup) (dis : ∀ i ∈ ss, i ∉ seen) :
    checked step dup ss seen = sequence step ss := by
  induction ss generalizing seen with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have next : ∀ i ∈ ss, i ∉ s::seen := by
      intro i hi he
      rcases List.mem_cons.mp he with rfl | h
      · contradiction
      exact dis _ (List.mem_cons_of_mem _ hi) h
    funext a
    cases a with
    | none =>
      rw [checked,ite_eq_right (dis s (by simp)),ih _ nd next,sequence]
      rfl
    | some v => rw [absorbs,checked]

def averageStep (a : Option V) := (uniformOfFintype Digest).bind fun s => advance step s a

theorem fresh (r : ℕ) (a : Option V) :
    ((uniformOfFintype (Words r)).bind fun x => sequence step (List.ofFn x) a) =
      campaign (averageStep step) r a := by
  induction r generalizing a with
  | zero => simp [sequence,campaign]
  | succ r ih =>
    rw [head_bind (E := Digest)]
    simp only [List.ofFn_succ,Fin.cons_zero,sequence,campaign,averageStep,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext s
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext ih)

def helper := (uniformOfFintype (Words 8)).bind fun x => checked step dup (List.ofFn x) [] none

theorem retry_loss : Close (helper step dup) (campaign (averageStep step) 8 none)
    (28 / (radix : ℝ)) := by
  have e : (28 : ℝ) = Fintype.card PairIndex := by rw [Fresh.count]; norm_num
  rw [e,← fresh]
  apply sites _ _ _ repeats
  · intro x clean
    have inj : Function.Injective x := by
      intro i j he
      rcases lt_trichotomy i j with h|h|h
      · exact (clean ⟨(i,j),h⟩ he).elim
      · assumption
      · exact (clean ⟨(j,i),h⟩ he.symm).elim
    rw [unique step dup _ _ (List.nodup_ofFn.mpr inj) (by simp)]
  · intro p
    exact guess p.val.1 (fun s => s p.val.2) (fun _ _ eq => eq _ (ne_of_gt p.property))
      _ (fun _ h => h)

#print axioms retry_loss
#print axioms fresh
#print axioms unique
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
