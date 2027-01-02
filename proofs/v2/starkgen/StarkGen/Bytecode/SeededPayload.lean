import StarkGen.Bytecode.SeededFold

/-! Public message encoding and opening transcript payloads. Channels
are ordered base, ordinary helpers, U, V, D on the claims row. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

open Finset
variable {d : Description}
local notation "cfg" => cfgOf d
abbrev Msg (d : Description) := Messages (cfgOf d) M F

def putM (x : M) : Bytes := le 4 x.val
def putF (x : F) : Bytes := (List.ofFn (coordinates x)).flatMap putM
def putG (x : Pair) := putF x.1 ++ putF x.2

theorem sizeF (x : F) : (putF x).length = 20 := by
  have size (xs : List M) : (xs.flatMap putM).length = xs.length * 4 := by
    induction xs <;> simp [putM, *]; omega
  rw [putF,size,List.length_ofFn]

theorem sizeG (x : Pair) : (putG x).length = 40 := by simp [putG,sizeF]

def ext (v : Msg d) (j : ℕ) : Obs cfg F :=
  if h : j < (cfg).cols-(cfg).base-3 then v.ordinary.2 ⟨j,h⟩
  else if j = (cfg).cols-(cfg).base-3 then v.hidingColumns.1
  else if j = (cfg).cols-(cfg).base-2 then v.hidingColumns.2
  else (v.maskDirect,v.maskClaim)

def col (v : Msg d) (j : ℕ) : Obs cfg F :=
  if h : j < (cfg).base then liftObs (v.ordinary.1 ⟨j,h⟩) else ext v (j-(cfg).base)

def atPoint (v : Msg d) (i j : ℕ) :=
  let a := col v j
  if i = d.shape.nOpen then a.2 else
    extendAt a.1.1 (if i < d.shape.nOpen then i else i-1)

def rowBytes (v : Msg d) (i : ℕ) :=
  (List.range (cfg).cols).flatMap (fun j => putF (atPoint v i j))

def claims (v : Msg d) := (List.range (cfg).openings).flatMap (rowBytes v)
def oodBytes (v : Msg d) :=
  (List.range (cfg).k).flatMap (fun i => rowBytes v ((cfg).openings+i))

def roundBytes (v : Msg d) (i : Fin (cfg).n) :=
  putF (v.rounds i).1 ++ (List.ofFn (v.rounds i).2).flatMap putF

def semanticPayload (v : Msg d) (row : ℕ) :=
  if row+1 = d.protocol.nCh then putF v.initial
  else if h : d.protocol.nCh ≤ row ∧ row-d.protocol.nCh < (cfg).n then
    roundBytes v ⟨row-d.protocol.nCh,h.2⟩
  else if row = d.protocol.nCh+(cfg).n then claims v else []

def semantic (v : Msg d) (root : Digest) :=
  (List.range (d.protocol.nCh+(cfg).n+1)).flatMap fun i =>
    if i = d.protocol.preC2 then record 1 (word root)
    else record (if i+1 < d.protocol.nCh then 0 else
      if i = d.protocol.nCh+(cfg).n then 3 else 2) (semanticPayload v i)

def polyBytes (v : Msg d) (i : Fin 2) := (List.ofFn (v.folds.polys i)).flatMap putG
def finalBytes (v : Msg d) := (List.ofFn v.folds.finalVector).flatMap putG
def certBytes (v : Msg d) (i : Fin ((cfg).n-4)) :=
  (List.ofFn (v.folds.certificate i)).flatMap putG

def leafBytes (v : Msg d) (tree : Tree) (i : Fin (cfg).q) :=
  (List.finRange 4).flatMap fun s =>
    let j : Fin (4*(cfg).q) := ⟨4*i.val+s.val,by omega⟩
    if tree = 0 then (List.finRange (cfg).base).flatMap (fun c =>
      putM ((v.ordinary.1 c).1.2 j)) ++ putF (v.maskDirect.2 j)
    else if tree = 1 then (List.range ((cfg).cols-(cfg).base-1)).flatMap fun c =>
      putF ((ext v c).1.2 j)
    else putG (v.folds.opened i s)

def claim (p : BlocksAt) (v : Msg d) : Pair :=
  v.boundary + ∑ i ∈ range ((cfg).openings+(cfg).k),
    scalar p.kappa ^ (1+i) • ∑ j ∈ range (cfg).cols, atPoint v i j • weight p j

def finishRound (cs : Fin 6 → Pair) (a claim : Pair) :=
  let c4 := (4:F)⁻¹ • claim - cs 0
  [cs 5,cs 4,c4,cs 3,cs 2,cs 1,cs 0].foldl (fun v c => mul v a + c) 0

def lineValue (p : BlocksAt) (v : Msg d) (i : Fin (cfg).q) : Pair :=
  let a := v.folds.opened i
  let z := v.inverses i
  let x := algebraMap M F (z 2) • (a 0 - a 1)
  let y := algebraMap M F (z 3) • (a 3 - a 2)
  let t := algebraMap M F (z 4)
  let u := a 0 + a 1
  let w := a 2 + a 3
  (scalar p.rho ^ i.val / 4) • cubic (quad p.fold1) (u+w) (x+y) (t • (u-w)) (t • (x-y))

def row49 (p : BlocksAt) (v : Msg d) :=
  let first := finishRound (v.folds.polys 0) (quad p.fold0) (claim p v)
  putG (finishRound (v.folds.polys 1) (quad p.fold1) first) ++ putG (∑ i, lineValue p v i)

/-- The dispatcher prepends the folded root on row 33. The chain
identifier disambiguates equal semantic and opening row numbers. -/
def openingPayload (p : BlocksAt) (v : Msg d) (row : ℕ) : Bytes :=
  match row with
  | 30 => oodBytes v
  | 31 => putG v.boundary
  | 32 => polyBytes v 0
  | 33 => polyBytes v 1
  | 34 => finalBytes v
  | 49 => row49 p v
  | _ => if h : 50 ≤ row ∧ row-50 < (cfg).n-4 then certBytes v ⟨row-50,h.2⟩ else []

theorem cert_size (v : Msg d) (i : Fin ((cfg).n-4)) : (certBytes v i).length = 80 := by
  simp [certBytes,List.ofFn_succ,sizeG]

theorem payload_size (p : BlocksAt) (v : Msg d) : (row49 p v).length = 80 := by
  simp [row49,sizeG]

#print axioms leafBytes
#print axioms openingPayload
#print axioms cert_size
#print axioms payload_size
end SourceModel
end StarkGen.Zk.Prefix.Seeded
