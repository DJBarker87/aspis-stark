import StarkGen.Bytecode.SeededLocal
import StarkGen.Bytecode.SeededOrdered

/-! Formats on a fixed block tape. Leaf salts, transcript states and
Merkle children occupy 32 bytes at a known offset within their own call.
No common offset between different calls is required. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace Future

namespace Format
variable {n m : ℕ}

structure Entry (n : ℕ) where
  on : Bool
  pre : Bytes
  left : Fin n
  tail : Bytes
  right : Option (Fin n)
  post : Bytes

def bytes (e : Entry n) (x : Words n) :=
  e.pre ++ (word (x e.left) ++ (e.tail ++ e.right.elim [] (fun i => word (x i) ++ e.post)))

def request (e : Entry n) (x : Words n) := if e.on then some (bytes e x) else none

def mark (hide : Fin n → Bool) (e : Entry n) :=
  if hide e.left then e.left else e.right.getD e.left

theorem recover (e : Entry n) (x y : Words n) (eq : bytes e x = bytes e y) :
    x e.left = y e.left ∧ ∀ j, e.right = some j → x j = y j := by
  have h := List.append_cancel_left eq
  have a : word (x e.left) = word (y e.left) := by simpa [word] using congrArg (List.take 32) h
  refine ⟨word_inj a,?_⟩
  intro j hj
  rw [a,hj] at h
  exact word_inj (List.append_cancel_right (List.append_cancel_left (List.append_cancel_left h)))

def decode (e : Entry n) (i : Fin n) (k : Bytes) : Digest :=
  if h : ∃ x, bytes e x = k then h.choose i else 0

theorem marked (hide : Fin n → Bool) (e : Entry n) (x : Words n) :
    decode e (mark hide e) (bytes e x) = x (mark hide e) := by
  unfold decode
  split
  next h =>
    obtain ⟨a,b⟩ := recover e _ _ h.choose_spec
    unfold mark
    split
    · exact a
    · cases he : e.right with
      | none => exact a
      | some j => exact b j he
  next h => exact (h ⟨x,rfl⟩).elim

/-- The first input of one slot is absent from the other, or both
derive from the same word with different suffixes. -/
def apart (e f : Entry n) :=
  e.left ≠ f.left ∧ f.right ≠ some e.left

def compatible (e f : Entry n) :=
  e.on = false ∨ f.on = false ∨ apart e f ∨ apart f e ∨
    (e.left = f.left ∧ e.pre = f.pre ∧ e.right = none ∧ f.right = none ∧ e.tail ≠ f.tail)

def clash (e f : Entry n) (x : Words n) :=
  e.on = true ∧ f.on = true ∧ bytes e x = bytes f x

theorem independent (e f : Entry n) (h : apart e f) (x y : Words n)
    (eq : ∀ j, j ≠ e.left → x j = y j) : bytes f x = bytes f y := by
  unfold bytes
  rw [eq _ h.1.symm]
  cases a : f.right with
  | none => rfl
  | some i =>
    have ne : i ≠ e.left := by rintro rfl; exact h.2 a
    simp only [Option.elim,eq i ne]

theorem rare (e f : Entry n) (h : compatible e f) (E : Words n → Prop)
    (sub : ∀ x, E x → clash e f x) :
    avg (uniformOfFintype (Words n)) (fun x => if E x then 1 else 0) ≤ 1 / (radix : ℝ) := by
  have never (no : ∀ x, ¬ clash e f x) : ∀ x, ¬ E x :=
    fun x he => no x (sub x he)
  rcases h with h|h|h|h|⟨l,p,a,b,ne⟩
  · simp [avg,never (by simp [clash,h])]
  · simp [avg,never (by simp [clash,h])]
  · refine guess e.left (fun x => decode e e.left (bytes f x))
      (fun x y eq => congrArg _ (independent e f h x y eq)) E ?_
    intro x hx
    rw [← (sub x hx).2.2]
    simpa only [mark,ite_true] using (marked (fun _ => true) e x).symm
  · refine guess f.left (fun x => decode f f.left (bytes e x))
      (fun x y eq => congrArg _ (independent f e h x y eq)) E ?_
    intro x hx
    rw [(sub x hx).2.2]
    simpa only [mark,ite_true] using (marked (fun _ => true) f x).symm
  · have no : ∀ x, ¬clash e f x := by
      rintro x ⟨_,_,eq⟩
      simp [bytes,l,p,a,b,ne] at eq
    simp [avg,never no]

inductive Answer (n : ℕ)
  | known (y : Digest)
  | label (i : Fin n)

def value (x : Words n) : Answer n → Digest
  | .known y => y
  | .label i => x i

def shown (hide : Fin n → Bool) : Answer n → Prop
  | .known _ => True
  | .label i => hide i = false

def fill (v : Visible n radix) : Words n := fun i => (v i).getD 0

def recordAt (e : Entry n) (a : Answer n) (v : Visible n radix) :=
  (request e (fill v)).map (fun k => (k,value (fill v) a))

theorem rebuild (hide : Fin n → Bool) (e : Entry n) (a : Answer n)
    (showKey : hide (mark hide e) = false)
    (showAnswer : shown hide a) (x : Words n) :
    let v := fun i => if hide i then none else some (x i)
    recordAt e a v = (request e x).map (fun k => (k,value x a)) := by
  intro v
  have atWord (i) (h : hide i = false) : fill v i = x i := by simp [v,fill,h]
  have ans : value (fill v) a = value x a := by
    cases a with
    | known _ => rfl
    | label i => exact atWord i showAnswer
  have left : hide e.left = false := by
    cases h : hide e.left <;> simp_all [mark]
  have right (j) (hj : e.right = some j) : hide j = false := by
    simpa [mark,hj,left] using showKey
  unfold recordAt request bytes
  rw [atWord _ left,ans]
  cases h : e.right with
  | none => rfl
  | some i => simp only [Option.elim,atWord i (right _ h)]

#print axioms marked
#print axioms rare
#print axioms rebuild
end Format
end Future
end StarkGen.Zk.Prefix.Seeded
