import StarkGen.Bytecode.SeededRequests

/-! A fresh set of eight seeds per request. The state machine suppresses every step after publication until the next request. -/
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
open Fresh
variable {J : Type} (step : Digest → J → PMF J) (dup : J → PMF J)

def play : List Digest → J → PMF J
  | [], j => PMF.pure j
  | s::ss, j => (step s j).bind (play ss)

def check : List Digest → List Digest → J → PMF J
  | [], _, j => PMF.pure j
  | s::ss, seen, j =>
    (if s ∈ seen then dup j else step s j).bind (check ss (s::seen))

theorem clean (ss seen : List Digest) (nd : ss.Nodup) (dis : ∀ i ∈ ss, i ∉ seen) :
    check step dup ss seen = play step ss := by
  induction ss generalizing seen with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have rest : ∀ i ∈ ss, i ∉ s::seen := by
      intro i hi he
      rcases List.mem_cons.mp he with rfl | h
      · contradiction
      exact dis _ (List.mem_cons_of_mem _ hi) h
    funext j
    rw [check,ite_eq_right (dis s (by simp)),ih _ nd rest,play]

def avgStep (j : J) := (uniformOfFintype Digest).bind fun s => step s j
def request (j : J) := (uniformOfFintype (Words 8)).bind fun x =>
  check step dup (List.ofFn x) [] j

theorem independent (r : ℕ) (j : J) :
    ((uniformOfFintype (Words r)).bind fun x => play step (List.ofFn x) j) =
      campaign (avgStep step) r j := by
  induction r generalizing j with
  | zero => simp [play,campaign]
  | succ r ih =>
    rw [head_bind (E := Digest)]
    simp only [List.ofFn_succ,Fin.cons_zero,play,campaign,avgStep,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext s
    rw [PMF.bind_comm]
    exact congrArg (PMF.bind _) (funext ih)

theorem cost (j : J) : Close (request step dup j) (campaign (avgStep step) 8 j)
    (28 / (radix : ℝ)) := by
  have e : (28 : ℝ) = Fintype.card PairIndex := by rw [Fresh.count]; norm_num
  rw [e,← independent]
  apply sites _ _ _ repeats
  · intro x ok
    have inj : Function.Injective x := by
      intro i k he
      rcases lt_trichotomy i k with h|h|h
      · exact (ok ⟨(i,k),h⟩ he).elim
      · assumption
      · exact (ok ⟨(k,i),h⟩ he.symm).elim
    rw [clean step dup _ _ (List.nodup_ofFn.mpr inj) (by simp)]
  · intro p
    exact guess p.val.1 (fun s => s p.val.2) (fun _ _ eq => eq _ (ne_of_gt p.property))
      _ (fun _ h => h)

theorem append (f : J → PMF J) (u v : ℕ) (j : J) :
    campaign f (v+u) j = (campaign f u j).bind (campaign f v) := by
  induction u generalizing j with
  | zero => simp [campaign]
  | succ u ih =>
    change (f j).bind (campaign f (v+u)) = ((f j).bind (campaign f u)).bind (campaign f v)
    rw [PMF.bind_bind,funext ih]

theorem groups (f : J → PMF J) (Q : ℕ) (j : J) :
    campaign (campaign f 8) Q j = campaign f (8*Q) j := by
  induction Q generalizing j with
  | zero => rfl
  | succ Q ih => rw [campaign,Nat.mul_succ,append,funext ih]

theorem duplicates [Fintype J] (Q : ℕ) (j : J) :
    Close (campaign (request step dup) Q j) (campaign (avgStep step) (8*Q) j)
      (Q * (28 / (radix : ℝ))) := by
  rw [← groups]
  exact Prefix.compose _ _ _ (cost step dup) Q j

#print axioms duplicates
end Requests

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
