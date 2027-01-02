import StarkGen.Bytecode.SeededClock

/-! Byte requests for the 10-variable schedule of prove_inner. Offsets
in the transcript are relative to the end of the preceding tree.
Each padding slot has no request. The row machine supplies messages,
successful counters and stopping decisions from the strict prefix. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Clock
abbrev PastWords := ℕ → Digest

structure SourceRows where
  domain : Bytes
  id : Digest
  pub : Bytes
  openingDomain : Bytes
  variant : ℕ
  cols : ℕ
  fits : cols ≤ 129
  enabled : ℕ → PastWords → Bool
  payload : ℕ → PastWords → Bytes
  counters : PastWords → Bytes
  lastQueryBlock : PastWords → Fin 8
  fibre : Tree → ℕ → PastWords → Bytes
  fold : ℕ → PastWords → Digest → Digest → Bytes

variable (r : SourceRows) (l : ℕ)
def treeKey (b : Tree) (j : ℕ) (salt node : PastWords) (leaf : ℕ → Bytes) : Option Bytes :=
  if j < l then some (leafHash b (leaf j) (salt j))
  else if j+1 < 2*l then some (parentHash (node (2*(j-l))) (node (2*(j-l)+1)))
  else none

def opRow (state : Digest) (row : ℕ) (p : Bytes) :=
  absorb state row (le 4 p.length ++ p)

def preRows (root : Digest) (u : PastWords) (j : ℕ) : Bytes :=
  if j = 0 then key (.seed r.domain r.id r.pub root)
  else
    let i := (j-1)/3
    let pos := 3*i
    match (j-1)%3 with
    | 0 => absorb (u pos) i (record 0 [])
    | 1 => word (u (pos+1)) ++ [1]
    | _ => word (u (pos+1)) ++ [2]

/-- Up to four OOD points with sixteen attempts each. The row-30
coefficient for column zero is fixed. The row-32 advances and both
challenge components are independent of any skipped reservations. -/
def middle (x : PastWords) (root last : Digest) (u : PastWords) (j : ℕ) : Option Bytes :=
  if j < 92 then
    let i := 4+j/4
    let p := 4*(j/4)
    match j%4 with
    | 0 =>
      let v := if i = 4 then last else u (p-2)
      let msg := if i = 4 then record 1 (word root)
        else if i < 16 then record 0 [] else record 2 (r.payload i x)
      some (absorb v i msg)
    | 1 => some (word (u p) ++ [1])
    | 2 => some (word (u p) ++ [2])
    | _ => none
  else if j = 92 then some (absorb (u 90) 27 (record 3 (r.payload 27 x)))
  else if j < 220 then
    let i := (j-93)/2
    if j%2 = 1 then some (word (u 92) ++ [1,i/16,i%16]) else none
  else if j = 220 then some (advance (u 92) (r.counters x))
  else if j = 222 then some (opening r.openingDomain r.variant (u 220))
  else if j = 224 then some (opRow (u 222) 30 (r.payload 30 x))
  else if 225 ≤ j ∧ j < 737 then
    let i := (j-225)/2
    let col := 1+i/2
    if j%2 = 1 ∧ col < r.cols then some (word (u 224) ++ [1,col,i%2]) else none
  else if j = 738 then some (advance (u 224) [])
  else if j = 740 then some (opRow (u 738) 31 (r.payload 31 x))
  else if j = 741 then some (word (u 740) ++ [1])
  else if j = 742 then some (advance (u 740) [])
  else if j = 744 then some (opRow (u 742) 32 (r.payload 32 x))
  else if j = 745 then some (word (u 744) ++ [1,0])
  else if j = 747 then some (word (u 744) ++ [1,1])
  else if j = 748 then some (advance (u 744) [])
  else none

def finalRows (x : PastWords) (root last : Digest) (u : PastWords) (j : ℕ) : Option Bytes :=
  if j = 0 then some (opRow last 33 (word root ++ r.payload 33 x))
  else if j = 1 then some (word (u 0) ++ [1,0])
  else if j = 3 then some (word (u 0) ++ [1,1])
  else if j = 4 then some (advance (u 0) [])
  else if j = 6 then some (opRow (u 4) 34 (r.payload 34 x))
  else if 7 ≤ j ∧ j ≤ 22 then
    let p := 6+2*((j-7)/2)
    some (word (u p) ++ [if j%2 = 1 then 1 else 2])
  else if 24 ≤ j ∧ j < 56 then
    let i := (j-24)/4
    let row := if i = 0 then 35 else 48+i
    let p := 24+4*i
    let prev := if i = 0 then 8 + 2*(r.lastQueryBlock x).val else p-2
    match j%4 with
    | 0 => some (opRow (u prev) row (if i = 0 then [] else r.payload row x))
    | 1 => some (word (u p) ++ [1])
    | 2 => some (advance (u p) [])
    | _ => none
  else none

def atOffset (x : PastWords) (p : ℕ) : PastWords := fun j => x (p+j)

def issue (c : ℕ) (x : PastWords) (j : ℕ) : Option Bytes :=
  let salt := atOffset x (c*256)
  let u := atOffset salt (3*l)
  let mid := atOffset u (4*l+13)
  if j < 2*l then treeKey l 0 j salt u (fun i => r.fibre 0 i x)
  else if j < 2*l+13 then some (preRows r (u (2*l-2)) (atOffset u (2*l)) (j-2*l))
  else if j < 4*l+13 then
    treeKey l 1 (j-(2*l+13)) (atOffset salt l) (atOffset u (2*l+13)) (fun i => r.fibre 1 i x)
  else if j < 4*l+763 then middle r x (u (4*l+11)) (u (2*l+12)) mid (j-(4*l+13))
  else if j < 6*l+763 then
    treeKey l 2 (j-(4*l+763)) (atOffset salt (2*l)) (atOffset u (4*l+763))
      (fun i => if i < l/4 then r.fold i x (mid 745) (mid 747) else List.replicate 160 0)
  else finalRows r x (u (6*l+761)) (mid 748) (atOffset u (6*l+763)) (j-(6*l+763))

def dispatch (c : ℕ) : Code (width c l) := fun i past =>
  let x := fun j => if h : j < i.val then past ⟨j,h⟩ else 0
  let j := i.val-(c*256+3*l)
  if r.enabled j x then issue r l c x j else none

theorem scalar32 (x : PastWords) (root last : Digest) (u : PastWords) :
    middle r x root last u 745 = some (word (u 744) ++ [1,0]) ∧
    middle r x root last u 747 = some (word (u 744) ++ [1,1]) ∧
    middle r x root last u 748 = some (advance (u 744) []) := by
  simp only [middle]
  norm_num

theorem folded_leaf (c : ℕ) (x : PastWords) (i : Fin l) :
    let salt := atOffset x (c*256)
    let mid := atOffset (atOffset salt (3*l)) (4*l+13)
    issue r l c x (4*l+763+i.val) =
      some (leafHash 2 (if i.val < l/4 then r.fold i.val x (mid 745) (mid 747)
        else List.replicate 160 0) (salt (2*l+i.val))) := by
  intro salt mid
  unfold issue
  dsimp only
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rw [treeKey,ite_eq_left i.isLt]
  rfl

theorem registered (x : PastWords) (root last : Digest) (u : PastWords) :
    middle r x root last u 220 = some (word (u 92) ++ [2] ++ r.counters x) ∧
    middle r x root last u 222 =
      some (r.openingDomain ++ [r.variant] ++ word (u 220)) := by
  norm_num [middle,advance,opening]

#print axioms registered
#print axioms dispatch
#print axioms scalar32
#print axioms folded_leaf
end Clock
end StarkGen.Zk.Prefix.Seeded
