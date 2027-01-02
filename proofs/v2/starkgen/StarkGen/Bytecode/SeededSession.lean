import StarkGen.Bytecode.SeededRows

/-! The session receives the two source arrays with optional entries
for exhausted cells. Counter positions are private. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete


variable {H S R : Type} {m n a q : ℕ} {d : Description}

abbrev Seen (S H : Type) (n q : ℕ) := Lazy.Session Bytes S H radix n q

structure Attempt (d : Description) (S H R : Type) (n m q : ℕ) where
  hashes : Lazy.Program Bytes radix m
  split : Words m ≃ Blocks d R × Words n
  start : Words m → S
  view : Stream R → List (Option M) → List (Option F) → Seen S H n q

variable (base : ℕ) (h : Lazy.History Bytes radix a) (r : Attempt d S H R n m q)

def program : Lazy.Circuit Bytes S H (Blocks d R) (Seen S H n q) radix n m q where
  toProgram := r.hashes
  split := r.split
  start := r.start
  observe b :=
    let xs := (consume decodeF (cells d) b.1 []).reverse
    r.view b.2 ((xs.take base).map (Option.map fun y => coordinates y 0)) (xs.drop base)
  publicView := id

def observed (x : Stream R) : ColumnView H :=
  fun v w => experiment (Lazy.programmed h (r.view x v w))

def reply : Reply R H := fun x => asColumns base (observed h r x)

theorem pointwise : programmedAt decodeF h (program base r) (reply base h r) :=
  fun _ _ => rfl

theorem programmed [Fintype R] [Nonempty R] (s : Schedule m) (wire : ∀ b, Lazy.Wiring (program base r) b) :
    Source.programming (model (d := d) h (program base r) s (integrate (reply base h r))
      (fixed d (reply base h r))) decodeF :=
  programming decodeF h (program base r) s (reply base h r) wire (pointwise base h r)

def filled (ext : ℕ) (x : Stream R) :=
  (uniformOfFintype (Fin base → M)).bind fun v =>
    (uniformOfFintype (Fin ext → F)).bind fun w =>
      observed h r x (success v) (success w)

theorem filled_law (ext : ℕ) (size : cells d = base + ext) (x : Stream R) :
    fixed d (reply base h r) x = filled base h r ext x := by
  unfold fixed
  rw [size]
  exact column_law base ext (observed h r x)

#print axioms pointwise
#print axioms programmed
#print axioms filled_law
end StarkGen.Zk.Prefix.Seeded
