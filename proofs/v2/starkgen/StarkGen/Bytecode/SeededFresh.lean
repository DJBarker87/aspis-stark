import StarkGen.Bytecode.SeededResult

/-! try_prove_air_fresh uses eight independent seeds. Compare its duplicate
check to the same guard-only stopping rule on the independent vector. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Fresh
open Control
variable {E P V : Type}

inductive Failure (E : Type)
  | seed (err : E)
  | prove (err : Control.Error)

abbrev Draws (E : Type) := Fin 8 → Except E Digest
abbrev Outcome (E P : Type) := Except (Failure E) (P × ℕ)

def loop (check : Bool) (trySeed : Digest → Except Control.Error P)
    (s : Draws E) : List (Fin 8) → Outcome E P
  | [] => .error (.prove .guard)
  | i::is =>
    match s i with
    | .error e => .error (.seed e)
    | .ok y =>
      if check ∧ ∃ j < i, s j = .ok y then .error (.prove .config)
      else match trySeed y with
        | .ok p => .ok (p,i.val+1)
        | .error .guard => loop check trySeed s is
        | .error e => .error (.prove e)

def run (check : Bool) (trySeed : Digest → Except Control.Error P) (s : Draws E) :=
  loop check trySeed s (List.finRange 8)

abbrev PairIndex := { p : Fin 8 × Fin 8 // p.1 < p.2 }
def repeats (p : PairIndex) (s : Words 8) := s p.val.1 = s p.val.2

theorem count : Fintype.card PairIndex = 28 := by decide

variable (trial : Digest → Except Control.Error P)

theorem independent (s : Words 8) (clean : ∀ p, ¬ repeats p s) (is : List (Fin 8)) :
    loop true trial (E := Empty) (fun i => .ok (s i)) is =
      loop false trial (E := Empty) (fun i => .ok (s i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have no : ¬ ∃ j < i, s j = s i := by
      rintro ⟨j,h,e⟩
      exact clean ⟨(j,i),h⟩ e
    simp only [loop,Except.ok.injEq,no,and_false,ite_false,ih]

theorem duplicate_loss (post : Words 8 → Outcome Empty P → PMF V) :
    Close ((uniformOfFintype (Words 8)).bind fun s =>
      post s (run true trial (fun i => .ok (s i))))
      ((uniformOfFintype (Words 8)).bind fun s =>
        post s (run false trial (fun i => .ok (s i)))) (28 / (radix : ℝ)) := by
  have e : (28 : ℝ) = Fintype.card PairIndex := by rw [count]; norm_num
  rw [e]
  apply sites _ _ _ repeats
  · intro s h; unfold run; rw [independent trial s h]
  · intro p
    exact guess p.val.1 (fun s => s p.val.2) (fun _ _ eq => eq _ (ne_of_gt p.property))
      _ (fun _ h => h)

#print axioms count
#print axioms independent
#print axioms duplicate_loss
end Fresh
end SourceModel
end StarkGen.Zk.Prefix.Seeded
