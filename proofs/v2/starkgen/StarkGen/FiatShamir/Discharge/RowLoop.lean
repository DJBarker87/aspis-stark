import Mathlib.Data.List.OfFn

/-! Intermediate states of the two successful row loops. Each iteration
appends one challenge and continues, including the last iteration. -/
namespace StarkGen.FiatShamir.Discharge.Rust

variable {S K : Type}

theorem successive_states {step : ℕ → S → Option (ForInStep S)}
    (continues : ∀ i s t, step i s ≠ some (.done t))
    {n : ℕ} {s t : S} (ok : forIn (List.range n) s step = some t) :
    ∃ v : ℕ → S, v 0 = s ∧ v n = t ∧
      ∀ i < n, step i (v i) = some (.yield (v (i+1))) := by
  suffices aux : ∀ a m u, forIn (List.range' a m) u step = some t →
      ∃ v : ℕ → S, v 0 = u ∧ v m = t ∧
        ∀ i < m, step (a+i) (v i) = some (.yield (v (i+1))) by
    rw [List.range_eq_range'] at ok
    simpa using aux 0 n s ok
  intro a m
  induction m generalizing a with
  | zero =>
    intro u h
    exact ⟨fun _ => u,rfl,Option.some.inj h,fun i hi => by omega⟩
  | succ m ih =>
    intro u h
    rw [List.range'_succ, List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r,hr,h⟩ := h
    cases r with
    | done w => exact (continues a u w hr).elim
    | yield w =>
      obtain ⟨v,hv,last,steps⟩ := ih (a+1) w h
      refine ⟨fun i => Nat.casesOn i u v,rfl,last,?_⟩
      intro i hi
      cases i with
      | zero =>
        change step a u = some (.yield (v 0))
        rw [hv, hr]
      | succ i =>
        rw [show a + i.succ = a + 1 + i by omega]
        exact steps i (by omega)

theorem draw_list {n : ℕ} {v : ℕ → List K} {z : ℕ → K}
    (initial : v 0 = []) (append : ∀ i < n, v (i+1) = v i ++ [z i]) :
    v n = List.ofFn (fun i : Fin n => z i.val) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    rw [append n (by omega), ih (fun i hi => append i (by omega)),
      List.ofFn_succ', List.concat_eq_append]
    rfl

#print axioms successive_states
#print axioms draw_list
end StarkGen.FiatShamir.Discharge.Rust
