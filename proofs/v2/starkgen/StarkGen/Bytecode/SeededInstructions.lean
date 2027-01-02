import StarkGen.Bytecode.SeededProduce

/-! One instruction mentions at most two label positions. Offsets refer to
logical labels, independent of the physical order of public draws. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future.Format
def pin (d : Description) (i : ℕ) : Fin (n d) :=
  ⟨i % n d,Nat.mod_lt _ (by unfold n size; omega)⟩

def off (d : Description) : Entry (n d) := ⟨false,[],pin d 0,[],none,[]⟩
def one (d : Description) (i : ℕ) (s : Bytes) (p : Bytes := []) : Entry (n d) :=
  ⟨true,p,pin d i,s,none,[]⟩
def two (d : Description) (i j : ℕ) (s p t : Bytes) : Entry (n d) :=
  ⟨true,p,pin d i,s,some (pin d j),t⟩
def chain (d : Description) (i row : ℕ) (p : Bytes) :=
  one d i ([0,160+row] ++ le 4 p.length ++ p)
def treeStart (d : Description) (b : Tree) := 3*leaves d + b.val*(2*leaves d)
def top (d : Description) (b : Tree) := treeStart d b + (2*leaves d-2)
def state (d : Description) := 9*leaves d
def a0 (d : Description) := state d + 9
def a1 (d : Description) := a0 d + mid d

def tree (d : Description) (b : Tree) (payload : ℕ → Bytes) (j : ℕ) :=
  let l := leaves d
  let left := treeStart d b + 2*(j-l)
  if j < l then one d (saltIndex l b j) [] ([0x10,treeTag b] ++
    (if b = 2 ∧ l/4 ≤ j then List.replicate 160 0 else payload j))
  else if j+1 < 2*l then two d left (left+1) [] [0x52,2] []
  else off d

def first (d : Description) (h : Binding) (j : ℕ) :=
  if j = 0 then one d (top d 0) []
    (h.seedDomain ++ [1] ++ word h.airHash ++ le 4 h.publicInput.length ++ h.publicInput)
  else
    let i := (j-1)/3
    let prev := state d + 2*i
    match (j-1)%3 with
    | 0 => one d prev ([0,160+i] ++ record 0 [])
    | 1 => one d (prev+1) [1]
    | _ => one d (prev+1) [2]

def needPoint (d : Description) (p : BlocksAt) (i j : ℕ) :=
  (∀ k < i, (firstPoint p k d.protocol.oodMaxAttempts).isSome) ∧
    firstPoint p i j = none

def stage (h : Binding) (x : X d) (v : Msg d) (j : ℕ) :=
  let p := blocks x
  let i := j/2
  let draw := j%2 = 1
  let u := a0 d
  let k := kappaAt d
  if i < rowEnd d then
    let row := 4+i/2
    if i%2 = 1 then if draw then off d else one d (u+i-1) [2]
    else if draw then one d (u+i) [1]
    else if i = 0 then two d (u-1) (top d 1) ([0,164,1] ++ le 4 32) [] []
    else one d (u+i-1) ([0,160+row] ++
      record (if row+1 < d.protocol.nCh then 0 else 2) (semanticPayload v row))
  else if i < advanceAt d then
    let r := d.protocol.nCh+d.shape.n
    let pt := (i-rowEnd d)/d.protocol.oodMaxAttempts
    let trial := (i-rowEnd d)%d.protocol.oodMaxAttempts
    if draw then
      if needPoint d p pt trial then one d (u+rowEnd d) [1,pt,trial] else off d
    else if i = rowEnd d then one d (u+i-1) ([0,160+r] ++ record 3 (claims v)) else off d
  else if (ood d p).isNone then off d
  else if i = advanceAt d then
    if draw then off d else one d (u+rowEnd d) (2 :: counters d p)
  else if i+1 = affineAt d then
    if draw then off d else one d (u+i-1) [] (h.openingDomain ++ [h.variant])
  else if i+1 < k then
    let t := i-affineAt d
    if draw then one d (u+affineAt d) [1,1+t/2,t%2]
    else if t = 0 then chain d (u+i-1) 30 (oodBytes v) else off d
  else if i+1 = k then if draw then off d else one d (u+affineAt d) [2]
  else if i = k then if draw then one d (u+i) [1] else chain d (u+i-1) 31 (putG v.boundary)
  else if i = k+1 then if draw then off d else one d (u+k) [2]
  else if i < k+4 then
    if draw then one d (u+k+2) [1,i-(k+2)]
    else if i = k+2 then chain d (u+i-1) 32 (polyBytes v 0) else off d
  else if draw then off d else one d (u+k+2) [2]

def endStage (reg : Registered d) (x : X d) (v : Msg d) (j : ℕ) :=
  let p := blocks x
  let count := queryCount d (scanQueries d p)
  let u := a1 d
  let i := j/2
  let draw := j%2 = 1
  if i < 2 then
    if draw then one d u [1,i]
    else if i = 0 then two d (u-1) (top d 2) ([0,193] ++ le 4 (32+(polyBytes v 1).length))
      [] (polyBytes v 1)
    else off d
  else if i = 2 then if draw then off d else one d u [2]
  else if i < rhoAt d then
    if i = 3 ∧ ¬draw then chain d (u+2) 34 (finalBytes v)
    else if draw then if i-3 < count then one d (u+i) [1] else off d
    else if i-4 < count then one d (u+i-1) [2] else off d
  else if ¬ready x then off d
  else if i ≥ rhoAt d+2 ∧ ¬continueAt reg x then off d
  else
    let t := i-rhoAt d
    let row := if t < 2 then 35 else 48+t/2
    let prev := if t = 0 then u+3+count else u+i-1
    if t%2 = 1 then if draw then off d else one d prev [2]
    else if draw then one d (u+i) [1]
    else chain d prev row (openingPayload p v row)

theorem withRoot (v : Msg d) (x : Words (n d)) (i : ℕ) :
    let z := polyBytes v 1
    bytes (two d i (top d 2) ([0,193] ++ le 4 (32+z.length)) [] z) x =
      Clock.opRow (x (pin d i)) 33 (word (x (pin d (top d 2))) ++ z) := by
  simp [bytes,two,Clock.opRow,absorb,word,List.append_assoc]

#print axioms withRoot
#print axioms stage
#print axioms endStage
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
