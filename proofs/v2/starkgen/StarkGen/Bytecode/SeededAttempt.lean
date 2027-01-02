import StarkGen.Bytecode.SeededDraw

/-! The counter and salt slots are private inputs of the second program.
Only later slots can issue tree or transcript requests. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound.RO (Digest radix)
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

structure Calls (m : ℕ) where
  issue : Fin m → Words m → Option Call
  causal : ∀ i x y, (∀ j, j < i → x j = y j) → issue i x = issue i y

variable {d : Description} {b l q : ℕ} {S H : Type}
    (nc : cells d = number b) (ops : Calls (slots b l))

def script : Lazy.Program Bytes radix (slots b l) where
  input i x := if i.val < number b*256 + 3*l then none else (ops.issue i x).map key
  causal i x y h := by rw [ops.causal i x y h]

variable (init : Words (slots b l) → S)
  (observe : Stream Rest → List (Option M) → List (Option F) → Seen S H (labels l) q)

def attempt : Half d S H b l q :=
  ⟨script ops, Slots.rearrange nc l, init, observe⟩

theorem attempt_formats :
    formatted (program (b*511) (attempt nc ops init observe)) := by
  intro i x k e
  change (if i.val < number b*256 + 3*l then none else (ops.issue i x).map key) = some k at e
  split at e
  · contradiction
  obtain ⟨c,_,eq⟩ := Option.map_eq_some_iff.mp e
  exact ⟨c,eq⟩

theorem untouched (f : Oracle) (v : Words (slots b l))
    (i : Fin (slots b l)) (hi : i.val < number b*256 + 3*l) (t : ℕ)
    (lt : i.val < t) (le : t ≤ slots b l) :
    runDirect (script ops) f v t i = v i := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [runDirect,dite_eq_left (show t < slots b l from le)]
    by_cases h : i = ⟨t,le⟩
    · subst i
      rw [Function.update_self]
      simp only [script,ite_eq_left hi,Option.elim]
    · rw [Function.update_of_ne h]
      exact ih (by have ne : i.val ≠ t := fun e => h (Fin.ext e); omega) (by omega)

theorem attempt_cells (hb : b ≤ 253) (hl : l ≤ 2^32) (v : Words (4+slots b l))
    (f : Oracle) (i : Fin (cells d)) :
    let r := attempt nc ops init observe
    let z := runDirect r.hashes f (supply (padded hb hl) v f) (slots b l)
    counter decodeF 256 ((r.split z).1.1 i) =
      (scan (List.ofFn fun t : Fin 256 =>
        encode (.cell (v (seedPin 0)) (location hb (Fin.cast nc i)) t)) f).2 := by
  rw [prefix_draw nc hb hl v f i]
  apply congrArg (counter decodeF 256)
  funext t
  let u : Fin (number b*256) := finProdFinEquiv (Fin.cast nc i,t)
  let j : Fin (slots b l) := ⟨u.val,by unfold slots; omega⟩
  let a := supply (padded hb hl) v f
  have project (y : Words (slots b l)) : (Slots.rearrange nc l y).1.1 i t = y j := rfl
  change (Slots.rearrange nc l (runDirect (script ops) f a (slots b l))).1.1 i t =
    (Slots.rearrange nc l a).1.1 i t
  rw [project,project]
  exact untouched ops f a j (by dsimp [j]; omega) (slots b l) j.isLt le_rfl

theorem attempt_salts (hb : b ≤ 253) (hl : l ≤ 2^32) (v : Words (4+slots b l))
    (f : Oracle) (tree : Tree) (i : Fin l) :
    let r := attempt nc ops init observe
    let z := runDirect r.hashes f (supply (padded hb hl) v f) (slots b l)
    let u : Fin (3*l) := finProdFinEquiv (tree,i)
    (r.split z).2 ⟨u.val,by unfold labels; omega⟩ =
      saltAt f (v (seedPin 0)) tree ⟨i.val,lt_of_lt_of_le i.isLt hl⟩ := by
  intro r z u
  refine Eq.trans ?_ (Slots.salts nc hb hl v f tree i)
  let j : Fin (slots b l) := ⟨number b*256+u.val,by unfold slots; omega⟩
  let a := supply (padded hb hl) v f
  let k : Fin (labels l) := ⟨u.val,by unfold labels; omega⟩
  have project (y : Words (slots b l)) : (Slots.rearrange nc l y).2 k = y j := rfl
  change (Slots.rearrange nc l (runDirect (script ops) f a (slots b l))).2 k =
    (Slots.rearrange nc l a).2 k
  rw [project,project]
  exact untouched ops f a j (by dsimp [j]; omega) (slots b l) j.isLt le_rfl

#print axioms attempt_formats
#print axioms attempt_cells
#print axioms attempt_salts
end StarkGen.Zk.Prefix.Seeded
