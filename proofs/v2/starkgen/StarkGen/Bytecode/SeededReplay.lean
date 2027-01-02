import StarkGen.Bytecode.SeededSession

/-! Construct a whole-session cache from the replayable input/output
pairs. The reconstruction function only receives the visible labels.
Pin recovery compares two possible executions of the same slot. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Replay
variable {n m q : ℕ} {S H B : Type}

structure View (S H : Type) (n m q : ℕ) where
  hide : Fin n → Bool
  replay : Visible n radix → Fin m → Option (Bytes × Digest)
  start : Visible n radix → S
  ask : S → Bytes
  update : S → Digest → S
  finish : S → PMF H
  abort : PMF H

variable (r : View S H n m q)

def saved (v : Visible n radix) (k : Bytes) : Option Digest :=
  if h : ∃ y, ∃ i, r.replay v i = some (k,y) then some h.choose else none

def session : Seen S H n q :=
  ⟨r.hide,saved r,r.start,r.ask,r.update,r.finish,r.abort⟩

def visible (x : Words n) := Lazy.visible (session r) x

variable (g : Lazy.Program Bytes radix m) (e : Words m ≃ B × Words n)
  (view : B → View S H n m q)

def start (w : Words m) :=
  let r := view (e w).1
  r.start (visible r (e w).2)

def circuit : Lazy.Circuit Bytes S H B (View S H n m q) radix n m q :=
  ⟨g,e,view,session,start e view⟩

variable (b : B)
local notation "t" => fun x => e.symm (b,x)
local notation "v" => view b

/-- A byte address determines the marked word. This definition also
covers inactive slots, where the value of the decoder is irrelevant. -/
def extract (pin : Fin m → Fin n) (i : Fin m) (k : Bytes) : Digest :=
  if h : ∃ x, g.input i (t x) = some k then h.choose (pin i) else 0

def wiring (pin : Fin m → Fin n)
    (recover : ∀ i x y k, g.input i (t x) = some k → g.input i (t y) = some k →
      x (pin i) = y (pin i))
    (distinct : ∀ x : Words n, Function.Injective x → ∀ i j k,
      g.input i (t x) = some k → g.input j (t x) = some k → i = j)
    (rebuild : ∀ x i, (v).replay (visible (view b) x) i =
      if (v).hide (pin i) then none else
        (g.input i (t x)).map (fun k => (k,(t x) i))) :
    Lazy.Wiring (circuit g e view) b where
  pin := pin
  field := extract g e b pin
  separate := distinct
  protects x i k h := by
    unfold extract
    split
    next he => exact recover i _ _ k he.choose_spec h
    next he => exact (he ⟨x,h⟩).elim
  start x := by simp only [circuit,start,Equiv.apply_symm_apply,visible,session]
  publicEntry x k y h := by
    simp only [circuit,session] at h
    change saved (view b) (visible (view b) x) k = some y at h
    unfold saved at h
    split at h
    next a =>
      obtain ⟨i,hi⟩ := a.choose_spec
      rw [rebuild] at hi
      split at hi
      · contradiction
      obtain ⟨j,hj,eq⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨rfl,hy⟩ := Prod.mk.inj eq
      exact ⟨i,hj,hy.trans (Option.some.inj h)⟩
    · contradiction
  hidden x i k h miss := by
    change (v).hide (pin i) = true
    change g.input i (t x) = some k at h
    simp only [circuit,session] at miss
    change saved (view b) (visible (view b) x) k = none at miss
    by_contra no
    have hit : ∃ y, ∃ j, (v).replay (visible (view b) x) j = some (k,y) :=
      ⟨_,i,by rw [rebuild,ite_eq_right no,h]; rfl⟩
    rw [saved,dite_eq_left hit] at miss
    contradiction

#print axioms wiring
end Replay
end StarkGen.Zk.Prefix.Seeded
