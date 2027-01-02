import StarkGen.FiatShamir.Discharge.RowLoop
import StarkGen.FiatShamir.Discharge.RoundValue

/-! The successful certificate loop reads one pair of coefficients
for each final variable, starting at row 50. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Strict.Sequential (readG quad)
open V2.Sound.IOP.Sequential (running)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem certificate_rows (hash : Hash) (start last : Digest) (cert : Bytes)
    (initial current : G) (n : ℕ) (rs : List F)
    (ok : finalRoundsG hash start cert initial n = some (current,last,rs)) :
    ∃ (st : ℕ → Digest) (x : Fin n → F), st 0 = start ∧ st n = last ∧
      rs = List.ofFn x ∧
      (∀ i : Fin n, scalarF hash (st i.val) (50+i.val) (slice cert (80*i.val) 80) =
        some (x i, st (i.val+1))) ∧
      running (fun i => quad (slice cert (80*i.val) 80)) (toG ∘ x) initial n = current := by
  unfold finalRoundsG at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨endState,loop,he⟩ := ok
  cases Option.some.inj he
  obtain ⟨v,init,done,steps⟩ := successive_states (ok := loop) (by
    intro i s t h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,⟨_,_⟩,_,h⟩ := h
    cases Option.some.inj h)
  subst endState
  let row := fun i => slice cert (80*i) 80
  have step (i : ℕ) (hi : i < n) :
      ∃ x, scalarF hash (v i).2.1 (50+i) (row i) = some (x,(v (i+1)).2.1) ∧
        (v (i+1)).2.2 = (v i).2.2 ++ [x] ∧
        (v (i+1)).1 = (readG (row i) 1 * toG x +
          ((v i).1 - readG (row i) 0 - readG (row i) 0 - readG (row i) 1))*toG x + readG (row i) 0 := by
    have h := steps i hi
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,⟨x,s⟩,hx,he⟩ := h
    have e := ForInStep.yield.inj (Option.some.inj he)
    rw [← e]
    exact ⟨x,hx,rfl,rfl⟩
  choose! x draw append next using step
  refine ⟨fun i => (v i).2.1,fun i => x i.val,by dsimp only; rw [init],rfl,
    draw_list (v := fun i => (v i).2.2) (z := x) (by rw [init]) append,
    fun i => draw i.val i.isLt,?_⟩
  suffices h : ∀ k ≤ n, running (fun i => quad (row i.val))
      (fun i : Fin n => toG (x i.val)) initial k = (v k).1 from h n le_rfl
  intro k
  induction k with
  | zero => intro; rw [init]; rfl
  | succ i ih =>
    intro hi
    have lt : i < n := hi
    rw [running,dite_eq_left lt,ih lt.le,next i lt]
    exact cert_value (row i) (v i).1 (toG (x i))

#print axioms certificate_rows
end StarkGen.FiatShamir.Discharge.Rust
