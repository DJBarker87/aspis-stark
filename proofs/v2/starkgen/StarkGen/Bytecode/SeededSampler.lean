import StarkGen.Bytecode.SeededLayout

/-! prefix.rs::draw stops at the first successful counter. The complete
tape reserves words after this stop, but the output ignores them. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {A H : Type}

def uncons (n : ℕ) : (Fin (n+1) → A) ≃ A × (Fin n → A) where
  toFun x := (x 0, Fin.tail x)
  invFun y := Fin.cons y.1 y.2
  left_inv x := by funext i; cases i using Fin.cases <;> simp [Fin.tail]
  right_inv y := by simp

theorem first [Fintype A] [Nonempty A] (n : ℕ) (k : A → (Fin n → A) → PMF H) :
    (uniformOfFintype (Fin (n+1) → A)).bind (fun w => k (w 0) (Fin.tail w)) =
      (uniformOfFintype A).bind fun x => (uniformOfFintype _).bind (k x) :=
  (bind_uniform_equiv (uncons n) (fun y => k y.1 y.2)).trans
    (uniform_prod_bind (fun y => k y.1 y.2)).symm

variable (decode : Fin orderF ≃ F)
def counter : (n : ℕ) → Words n → Option F
  | 0, _ => none
  | n+1, w =>
    let a := V2.ZK.draw decode (w 0)
    if a.isSome then a else counter n (Fin.tail w)

theorem counter_law (k : Option F → PMF H) (n : ℕ) :
    experiment (fun w => k (counter decode n w)) = (draws decode radix n).bind k := by
  unfold experiment
  induction n with
  | zero => simp [counter,draws]
  | succ n ih =>
    simp only [counter]
    rw [first n (fun x v => k (if (V2.ZK.draw decode x).isSome then
      V2.ZK.draw decode x else counter decode n v)), draws, PMF.bind_bind,
      V2.ZK.sample, PMF.bind_map]
    congr 1
    funext x
    simp only [Function.comp_apply]
    split <;> simp [ih]

abbrev Private (n : ℕ) := Fin n → Words 256

/-- V2.ZK.rows accumulates its list in reverse write order. -/
def consume : (n : ℕ) → Private n → List (Option F) → List (Option F)
  | 0, _, xs => xs
  | n+1, w, xs => consume n (Fin.tail w) (counter decode 256 (w 0) :: xs)

theorem consume_law (k : List (Option F) → PMF H) (n : ℕ) (xs : List (Option F)) :
    (uniformOfFintype (Private n)).bind (fun w => k (consume decode n w xs)) =
      rows (draws decode radix 256) k n xs := by
  induction n generalizing xs with
  | zero => simp [consume,rows]
  | succ n ih =>
    simp only [consume]
    rw [first n (fun x v => k (consume decode n v (counter decode 256 x :: xs))), rows]
    simp only [ih]
    exact counter_law decode (fun y => rows (draws decode radix 256) k n (y :: xs)) 256

#print axioms counter_law
#print axioms consume_law
end StarkGen.Zk.Prefix.Seeded
