import StarkGen.Bytecode.SeededPayload

/-! Tree::multiproof scans sorted distinct indices. Coalescing two
siblings consumes both positions and emits no sibling word. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

variable {d : Description} {l : ℕ}
local notation "cfg" => cfgOf d

def distinct (ix : List ℕ) := ix.mergeSort.eraseDups

def level : List ℕ → List ℕ × List ℕ
  | [] => ([],[])
  | [i] => ([i ^^^ 1],[i/2])
  | i::j::xs =>
    let paired := i/2 == j/2
    let rest := if paired then level xs else level (j::xs)
    ((if paired then [] else [i ^^^ 1]) ++ rest.1,i/2 :: rest.2)

theorem siblings (i : ℕ) (xs : List ℕ) :
    level (2*i::(2*i+1)::xs) = ((level xs).1,i::(level xs).2) := by
  rw [level]
  simp [show (2*i+1)/2 = i by omega]

def path : ℕ → List ℕ → List (ℕ × ℕ)
  | 0,_ => []
  | j+1,ix =>
    let step := level ix
    step.1.map (0,·) ++ (path j step.2).map (fun p => (p.1+1,p.2))

def selected (query : Fin (cfg).q → ℕ) (b : Tree) :=
  distinct (List.ofFn (fun i => if b = 2 then query i/4 else query i))

theorem folded_same (x y : Fin (cfg).q → ℕ) (h : ∀ i, x i / 4 = y i / 4) :
    selected x 2 = selected y 2 := by simp [selected,h]

theorem merged_once (u v : ℕ) (h : u/4 = v/4) :
    distinct [u/4,v/4] = [u/4] := by
  rw [h]
  simp [distinct,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]

def saltIndex (l : ℕ) (b : Tree) (i : ℕ) := b.val*l+i
def nodeIndex (l : ℕ) (b : Tree) (j i : ℕ) :=
  3*l + b.val*(2*l) + (2*l - 2*(l/2^j)) + i

def digest (x : Words (labels l)) (i : ℕ) := extendAt x i
def root (x : Words (labels l)) (b : Tree) :=
  digest x (3*l + b.val*(2*l) + (2*l-2))

def slot (query : Fin (cfg).q → ℕ) (b : Tree) :=
  (path (depth d b) (selected query b)).map fun z => nodeIndex (2^depth d b) b z.1 z.2

def cap (d : Description) (b : Tree) :=
  if b = 0 then d.slotNodes.1 else if b = 1 then d.slotNodes.2.1 else d.slotNodes.2.2

def pack (x : Words (labels l)) (ix : List ℕ) (size : ℕ) : Option Bytes :=
  if ix.length ≤ size then
    some (ix.flatMap (fun i => word (digest x i)) ++ List.replicate (32*(size-ix.length)) 0)
  else none

theorem length_pack (x : Words (labels l)) (ix : List ℕ) (size : ℕ) {bs}
    (ok : pack x ix size = some bs) : bs.length = 32*size := by
  have len (is : List ℕ) : (is.flatMap fun i => word (digest x i)).length = 32*is.length := by
    induction is <;> simp [word, *]; omega
  unfold pack at ok
  split at ok
  · cases ok
    rw [List.length_append,len,List.length_replicate]
    omega
  · contradiction

def openingBytes (v : Msg d) (query : Fin (cfg).q → ℕ) (x : Words (labels l))
    (i : Fin (cfg).q) :=
  let salt := fun b j => word (digest x (saltIndex l b j))
  leafBytes v 0 i ++ leafBytes v 1 i ++ salt 0 (query i) ++ salt 1 (query i) ++
    leafBytes v 2 i ++ salt 2 (query i / 4)

structure Binding where
  magic : Bytes
  variant : ℕ
  seedDomain : Bytes
  airHash : Digest
  publicInput : Bytes
  openingDomain : Bytes

def proof (header : Binding) (v : Msg d) (query : Fin (cfg).q → ℕ)
    (x : Words (labels l)) : Option Bytes := do
  let nodes ← (List.finRange 3).mapM fun b => pack x (slot query b) (cap d b)
  let preamble := header.magic ++ [header.variant] ++ List.replicate 7 0
  let body := semantic v (root x 1) ++ oodBytes v ++ putG v.boundary ++
    polyBytes v 0 ++ word (root x 2) ++ polyBytes v 1 ++ finalBytes v
  let openings := (List.finRange (cfg).q).flatMap (openingBytes v query x)
  let cert := (List.finRange ((cfg).n-4)).flatMap (certBytes v)
  let geometry := (List.finRange (cfg).q).flatMap fun i => (List.ofFn (v.inverses i)).flatMap putM
  return preamble ++ word (root x 0) ++ body ++ openings ++ nodes.flatten ++ cert ++ geometry

def report (header : Binding) (query : Fin (cfg).q → ℕ) (x : Words (labels l)) :
    Clock.Report d → Except Control.Error Bytes
  | none => .error .guard
  | some v =>
    match proof header v query x with
    | none => .error .slot
    | some bs =>
      if ∃ i j, v.inverses i j = 0 then .error .guard else .ok bs

#print axioms siblings
#print axioms merged_once
#print axioms length_pack
#print axioms folded_same
#print axioms report
end SourceModel
end StarkGen.Zk.Prefix.Seeded
