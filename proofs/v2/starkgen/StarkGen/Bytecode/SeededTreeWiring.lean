import StarkGen.Bytecode.SeededTree

/-! Cache a leaf hash if its salt is disclosed and a parent hash if
both children are disclosed. Otherwise the key contains a hidden word.
A visible sibling may itself have two hidden children. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Merkle
open V2.ZK.Hybrid
open V2.Sound.RO (Digest radix)
open scoped Classical
variable {l q : ℕ} {S H : Type}

structure Observer (l q : ℕ) (S H : Type) where
  hide : Slot l → Bool
  closed : ∀ i : Slot l, l ≤ i.val → hide (left i) = false → hide (right i) = false →
    hide i = false
  start : Visible (count l) radix → S
  ask : S → Bytes
  update : S → Digest → S
  finish : S → PMF H
  abort : PMF H

variable (d : Data l) (o : Observer l q S H)

def pin (i : Slot l) := if o.hide (left i) then left i else right i

def field (i : Slot l) (k : Bytes) : Digest :=
  if h : ∃ x, input d i x = some k then h.choose (pin o i) else 0

theorem protects (x : Words (count l)) (i : Slot l) (k : Bytes)
    (a : input d i x = some k) : field d o i k = x (pin o i) := by
  unfold field
  split
  next h =>
    have e := recover d i h.choose x k h.choose_spec a
    unfold pin; split <;> tauto
  next h => exact (h ⟨x,a⟩).elim

def visible (x : Words (count l)) : Visible (count l) radix :=
  fun i => if o.hide i then none else some (x i)

def complete (v : Visible (count l) radix) : Words (count l) := fun i => (v i).getD 0

def saved (v : Visible (count l) radix) : Cache := fun k =>
  if h : ∃ i, o.hide (pin o i) = false ∧ input d i (complete v) = some k then
    v h.choose
  else none

theorem public_input (i : Slot l) (x : Words (count l)) (e : o.hide (pin o i) = false) :
    input d i (complete (visible o x)) = input d i x ∧
    (l ≤ i.val → visible o x i = some (x i)) := by
  unfold pin at e
  split at e
  · simp_all
  next h =>
    have a : o.hide (left i) = false := Bool.eq_false_iff.mpr h
    refine ⟨dependencies d i _ _ (by simp [complete,visible,a]) (by simp [complete,visible,e]),?_⟩
    intro hi
    simp [visible,o.closed i hi a e]

theorem publicEntry (x : Words (count l)) (k : Bytes) (y : Digest)
    (e : saved d o (visible o x) k = some y) :
    ∃ i, input d i x = some k ∧ x i = y := by
  unfold saved at e
  split at e
  next h =>
    obtain ⟨a,b⟩ := h.choose_spec
    obtain ⟨same,vis⟩ := public_input d o h.choose x a
    rw [same] at b
    have le : l ≤ h.choose.val := by
      by_contra! lt
      rw [input,dite_eq_left lt] at b
      contradiction
    exact ⟨_, b, Option.some.inj ((vis le).symm.trans e)⟩
  · contradiction

theorem hidden (x : Words (count l)) (i : Slot l) (k : Bytes) (a : input d i x = some k)
    (e : saved d o (visible o x) k = none) : o.hide (pin o i) = true := by
  by_contra! h
  have no : o.hide (pin o i) = false := by simpa using h
  unfold saved at e
  split at e
  next g =>
    have ge := g.choose_spec.2
    have le : l ≤ g.choose.val := by
      by_contra! lt
      rw [input,dite_eq_left lt] at ge
      contradiction
    rw [(public_input d o _ x g.choose_spec.1).2 le] at e
    contradiction
  next g => exact g ⟨i,no,(public_input d o i x no).1.trans a⟩

def view : Lazy.Session Bytes S H radix (count l) q where
  hide := o.hide
  saved := saved d o
  start := o.start
  ask := o.ask
  update := o.update
  finish := o.finish
  abort := o.abort

def circuit : Lazy.Circuit Bytes S H Unit Unit radix (count l) (count l) q where
  toProgram := hashes d
  split := ⟨fun x => ((),x),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  observe := id
  publicView _ := view d o
  start x := o.start (visible o x)

theorem formats : formatted (circuit d o) := typed d

def wiring (u : Unit) : Lazy.Wiring (circuit d o) u where
  pin := pin o
  field := field d o
  separate := unique d
  protects := protects d o
  start _ := rfl
  publicEntry := publicEntry d o
  hidden := hidden d o

#print axioms formats
#print axioms wiring
end StarkGen.Zk.Prefix.Seeded.Merkle
