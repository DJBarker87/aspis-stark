import StarkGen.Bytecode.SeededTemplate
import StarkGen.Bytecode.SeededPersistentBound

/-! The renderer specifies only the public portion of the slot list.
Its replay is evaluated on visible labels. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

namespace Format
variable {n m q : ℕ} {H S B : Type}

abbrev Listing (n m : ℕ) := Fin m → Option (Entry n × Answer n)

def install (r : Replay.View S H n m q) (list : Listing n m) : Replay.View S H n m q :=
  { r with replay := fun v i => (list i).bind fun z => recordAt z.1 z.2 v }

variable (g : Lazy.Program Bytes radix m) (e : Words m ≃ B × Words n)
  (view : B → Replay.View S H n m q) (b : B)

structure Records where
  slots : Fin m → Entry n
  issued : ∀ i x, g.input i (e.symm (b,x)) = request (slots i) x
  pairs : ∀ i j, i ≠ j → compatible (slots i) (slots j)
  listed : ∀ i, let r := view b
    if r.hide (mark r.hide (slots i)) ∨ (slots i).on = false then
      ∀ v, r.replay v i = none
    else ∃ a, shown r.hide a ∧ (∀ x, value x a = e.symm (b,x) i) ∧
      ∀ v, r.replay v i = recordAt (slots i) a v

variable (d : Records g e view b)
local notation "t" => fun x => e.symm (b,x)
local notation "r" => view b

include d in
theorem reconstruct (x : Words n) (i : Fin m) :
    (r).replay (Replay.visible r x) i =
      if (r).hide (mark (r).hide (d.slots i)) then none else
        (g.input i (t x)).map (fun k => (k,(t x) i)) := by
  have h := d.listed i
  dsimp only at h
  rw [d.issued]
  split at h
  next a =>
    rw [h]
    rcases a with a | a
    · rw [ite_eq_left a]
    · simp [request,a]
  next a =>
    obtain ⟨y,showY,out,rep⟩ := h
    have v := Bool.eq_false_iff.mpr (not_or.mp a).1
    rw [rep,ite_eq_right (not_or.mp a).1]
    exact (rebuild (r).hide _ y v showY x).trans (by rw [out])

def localLaw (obs : B → Seen S H n q) (eq : ∀ i, obs i = Replay.session (view i))
    (data : Records g e view b) :
    Collision.Local (⟨g,e,obs,id,Replay.start e view⟩ :
      Lazy.Circuit Bytes S H B (Seen S H n q) radix n m q) b m := by
  rw [funext eq]
  let pin := fun i => mark (r).hide (data.slots i)
  let event := fun z : Fin m × Fin m => fun x =>
    z.1 ≠ z.2 ∧ clash (data.slots z.1) (data.slots z.2) x
  refine ⟨pin,(fun i => decode (data.slots i) (pin i)),event,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    by_cases ne : i = j
    · simp [event,avg,ne]
    exact rare _ _ (data.pairs i j ne) _ (fun _ h => h.2)
  · intro x clean i j k hi hj
    change g.input i (t x) = some k at hi
    change g.input j (t x) = some k at hj
    rw [data.issued,request] at hi hj
    split at hi <;> try contradiction
    split at hj <;> try contradiction
    exact by_contra fun ne => clean (i,j) ⟨ne,by assumption,by assumption,
      Option.some.inj (hi.trans hj.symm)⟩
  · intro x i k hi
    change g.input i (t x) = some k at hi
    rw [data.issued,request] at hi
    split at hi
    · rw [← Option.some.inj hi]
      exact marked _ _ _
    · contradiction
  · intro x
    simp only [Replay.start,Equiv.apply_symm_apply]
    rfl
  · intro x k y h
    simp only [id_eq,Replay.session] at h
    change Replay.saved r (Replay.visible r x) k = some y at h
    unfold Replay.saved at h
    split at h
    next a =>
      obtain ⟨i,hi⟩ := a.choose_spec
      rw [reconstruct g e view b data] at hi
      split at hi
      · contradiction
      obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨rfl,hy⟩ := Prod.mk.inj eq
      exact ⟨i,hj,hy.trans (Option.some.inj h)⟩
    · contradiction
  · intro x i k h miss
    change (r).hide (pin i) = true
    change g.input i (t x) = some k at h
    simp only [id_eq,Replay.session] at miss
    change Replay.saved r (Replay.visible r x) k = none at miss
    by_contra no
    have hit : ∃ y, ∃ j, (r).replay (Replay.visible r x) j = some (k,y) :=
      ⟨_,i,by rw [reconstruct g e view b data,ite_eq_right no,h]; rfl⟩
    rw [Replay.saved,dite_eq_left hit] at miss
    contradiction

#print axioms reconstruct
#print axioms localLaw
end Format
end Future
end StarkGen.Zk.Prefix.Seeded
