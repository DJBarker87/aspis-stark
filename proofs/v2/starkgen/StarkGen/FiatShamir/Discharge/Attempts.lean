import StarkGen.FiatShamir.Discharge.Draws
import StarkGen.FiatShamir.Schedule
import P7.Air

/-! Field draws in the schedule and the partial-oracle OOD retry loop. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem field_draws {n : ℕ} {Z : Type} (decode : (Fin n → F) ≃ Z)
    (x : Fin n → Digest) :
    pack (genFieldStream fieldEnum n).draw decode x =
      some (decode (ordinarySampleF ∘ x)) := by
  have ok (i : Fin n) : ∃ y, (genFieldStream fieldEnum n).draw (x i) = some y :=
    ⟨ordinarySampleF (x i),rfl⟩
  unfold pack
  rw [dite_eq_left ok]
  exact congrArg (fun f => some (decode f)) (funext fun i =>
    (Option.some.inj (ok i).choose_spec).symm)

theorem ood_slot (d : Description) (reg : Registered d)
    (x : GenRaw (genSchedule d reg fieldEnum)) (pad : GenPad d reg fieldEnum)
    (j : Fin d.protocol.oodPoints) (k : Fin d.protocol.oodMaxAttempts) :
    genBundle d reg fieldEnum (x,pad) ⟨.ood,j,k⟩ = x .ood j k := rfl

def parameter (t : Outside excluded) : F × F :=
  ((1-t.val^2)/(1+t.val^2), 2*t.val/(1+t.val^2))

theorem circle_draw (t : F) : circlePoint t =
    if h : t ∈ excluded then none else some (parameter ⟨t,h⟩) := by
  have hn : 1+t^2 ≠ 0 := by
    intro h
    apply V2.Sound.IOP.Payment.denominator t
    rw [h,zero_pow (by decide : 512 ≠ 0)]
  by_cases he : t ∈ excluded <;> simp [circlePoint,guard,parameter,he,hn]

/-- The first eligible value is the scheduled outside draw. For drawOOD the
reader uses the suffix [1,j,c], g is ordinarySampleF and circle_draw gives
the two decoder equations. A missing reply terminates the partial run. -/
theorem retry_spec {X Y Z : Type} (read : ℕ → Option X) (decode : X → Option Y)
    (m : Finset Z) (g : X → Z) (point : Outside m → Y)
    (reject : ∀ b, g b ∈ m → decode b = none)
    (accept : ∀ b (h : g b ∉ m), decode b = some (point ⟨g b,h⟩))
    (n c : ℕ) (x : Fin n → X) (served : ∀ i : Fin n, ∀ b, read (c+i.val) = some b → b = x i)
    (pt : Y) (k : UInt8) (ok : retry read decode n c = some (pt,k)) :
    ∃ t, outsideDraw m g n x = some t ∧ pt = point t := by
  induction n generalizing c with
  | zero => cases ok
  | succ n ih =>
    rw [retry] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,hb,ok⟩ := ok
    have he : b = x 0 := served 0 b (by simpa using hb)
    subst b
    rw [outsideDraw]
    split
    · rename_i h
      rw [reject _ h] at ok
      refine ih (c+1) (Fin.tail x) ?_ ok
      intro i b hb'
      exact served i.succ b (by simpa [Fin.val_succ, add_assoc, add_comm, add_left_comm] using hb')
    · rename_i h
      rw [accept _ h] at ok
      exact ⟨_,rfl,(Prod.mk.inj (Option.some.inj ok)).1.symm⟩

#print axioms retry_spec
#print axioms field_draws
#print axioms ood_slot
#print axioms circle_draw
end StarkGen.FiatShamir.Discharge.Rust
