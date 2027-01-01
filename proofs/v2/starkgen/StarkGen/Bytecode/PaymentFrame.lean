import StarkGen.Bytecode.Preserve
import StarkGen.Bytecode.PaymentConfig

/-! A frame for the packed arithmetic block. Only its destinations and
instruction kinds are inspected. No field expression is normalised. -/
namespace StarkGen.Bytecode.Payment
noncomputable section
variable {E : Type} [Field E]
local notation "pay" => payment_description

def quiet : Instr → Bool
  | .emit _ | .emitsum _ | .logup .. => false
  | i => (writes i).all fun x => 167 ≤ x && x < 439

theorem packed_quiet : packed.all quiet = true := by
  unfold packed
  simp only [List.all_append,Bool.and_eq_true]
  repeat' constructor

def start (e : Env E) := execList pay (loads ++ poseidon) e
def middle (e : Env E) := packed.foldl (step pay e) (start e)
def finish (e : Env E) := lookup.foldl (step pay e) (middle e)

private theorem quiet_outputs (d : Description) (e : Env E) (s : State E) (xs : List Instr)
    (h : xs.all quiet = true) :
    let r := xs.foldl (step d e) s
    r.cs = s.cs ∧ r.ss = s.ss ∧ countLU xs = 0 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨hc,hs,hl⟩ := ih (step d e s i) h.2
    have one : (step d e s i).cs = s.cs ∧ (step d e s i).ss = s.ss ∧ countLU [i] = 0 := by
      have hh := h.1
      cases i <;> first | exact ⟨rfl,rfl,rfl⟩ | cases hh |
        (simp only [step]; split <;> exact ⟨rfl,rfl,rfl⟩)
    exact ⟨hc.trans one.1,hs.trans one.2.1,(count_append [i] xs).trans
      (by rw [one.2.2,hl])⟩

theorem middle_outputs (e : Env E) : (middle e).cs = [] ∧ (middle e).ss = [] := by
  have h := quiet_outputs pay e (start e) packed packed_quiet
  exact ⟨h.1.trans (by rfl),h.2.1.trans (by rfl)⟩

theorem low (e : Env E) (r : ℕ) (h : r < 167) : (middle e).regs r = (start e).regs r := by
  apply preserve_regs
  intro i hi hx
  have q := List.all_eq_true.mp packed_quiet i hi
  have bound : (writes i).all (fun x => 167 ≤ x && x < 439) = true := by
    cases i <;> first | exact q | cases q
  have hh := List.all_eq_true.mp bound r hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  omega

def site : Site :=
  ⟨loads ++ poseidon ++ packed ++ [.selsum 439 0 79 143, .ldchs 440 0 4],emit ++ tail,
    444,0,2,79,143,439,[⟨440,441,77⟩,⟨442,443,78⟩]⟩

theorem unique : site.Unique pay := by
  constructor
  · change ((loads ++ poseidon ++ packed) ++ lookup) ++ emit ++ tail = _
    simp only [site,Site.ins,lookup,List.append_assoc,List.cons_append,List.nil_append]
  · have h := (quiet_outputs pay (E := ℚ) ⟨0,0,fun _ => false,0,0,0⟩ State.init packed packed_quiet).2.2
    simp only [site]
    rw [count_append,count_append,h]
    rfl
  · change countLU (emit ++ tail) = 0
    rw [count_append]; rfl

#print axioms low
#print axioms unique
end
end StarkGen.Bytecode.Payment
