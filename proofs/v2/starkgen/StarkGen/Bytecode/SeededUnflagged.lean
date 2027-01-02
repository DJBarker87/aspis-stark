import StarkGen.Bytecode.SeededControl
import StarkGen.Bytecode.SeededDraw

/-! A returning call to mask.rs::uniform_f is completely described by
one cycle of 256 digest tests. None in the cycle denotes divergence. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Control
open V2.Sound (F)
open V2.Sound.RO (Digest)
open scoped Classical V2.Sound.Concrete

private theorem extend (n : ℕ) (v : ℕ → Digest) (y : F)
    (h : counter decodeF n (fun i => v i.val) = some y) (m : ℕ) :
    counter decodeF (n+m) (fun i => v i.val) = some y := by
  induction n generalizing v with
  | zero => contradiction
  | succ n ih =>
    rw [counter] at h
    rw [Nat.succ_add,counter]
    split at h
    next e =>
      split
      · exact h
      next ne => exact (ne e).elim
    next ne =>
      split
      next e => exact (ne e).elim
      · exact ih (fun i => v (i+1)) h

variable (f : Oracle) (master : Digest)

def rowKeys (row : Index) :=
  List.ofFn fun i : Fin 256 =>
    "ASPIS-STARK:PROVER:MASK-COLUMN".toList.map Char.toNat ++
    word (maskSeed f master) ++ idx row ++ [i.val]

theorem cycle_eq (row : Index) :
    (scan (rowKeys f master row) f).2 = (fromSeed f master 256).2 row := by
  rw [rowKeys,scan_exact]
  simp only [fromSeed,maskColumn,uniformFuel]
  apply congrArg (counter decodeF 256)
  funext i
  change maskWord f (maskSeed f master) row i =
    maskWord f (maskSeed f master) row (Fin.ofNat 256 i.val)
  rw [show Fin.ofNat 256 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem returns_iff (row : Index) (y : F) :
    (∃ n, maskColumn f master n row = some y) ↔
      (scan (rowKeys f master row) f).2 = some y := by
  rw [cycle_eq]
  change _ ↔ maskColumn f master 256 row = some y
  let s := maskSeed f master
  let v := fun i : ℕ => maskWord f s row (Fin.ofNat 256 i)
  constructor
  · rintro ⟨n,h⟩
    cases e : maskColumn f master 256 row with
    | none =>
      have bad : maskColumn f master n row = none := wrap f s row e n
      exact (by rw [bad] at h; contradiction)
    | some z =>
      have a := extend n v y h 256
      have b := extend 256 v z e n
      rw [Nat.add_comm n 256] at a
      exact b.symm.trans a
  · exact fun h => ⟨256,h⟩

theorem branch_salt (n : ℕ) (b : Tree) (u : Index) :
    f (word ((fromSeed f master n).1 b) ++ idx u) = saltAt f master b u := rfl

#print axioms cycle_eq
#print axioms returns_iff
#print axioms branch_salt
end StarkGen.Zk.Prefix.Seeded.Control
