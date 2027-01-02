import StarkGen.Bytecode.SeededReader

/-! The public fibre and fold functions, in the quadratic basis (1,Y)
with Y² = −1. The dual fold reverses the odd channels. -/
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
abbrev Pair := Quad F
abbrev Vector := ℕ → Pair

def mul (a b : Pair) : Pair :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

def cubic (a x y z t : Pair) := x + mul a (y + mul a (z + mul a t))

def fold (q : Vector) (a : Pair) : Vector := fun j =>
  cubic a (q (4*j)) (q (4*j+1)) (q (4*j+2)) (q (4*j+3))

def dual (q : Vector) (a : Pair) : Vector := fun j =>
  (4:F)⁻¹ • cubic a (q (4*j)) (q (4*j+3)) (q (4*j+2)) (q (4*j+1))

def roundPoly (size : ℕ) (q w : Vector) (j : ℕ) : Pair :=
  (4:F)⁻¹ • ∑ i ∈ range (size/4), ∑ s ∈ range 4, ∑ t ∈ range 4,
    if s + ((4-t)%4) = j then mul (q (4*i+s)) (w (4*i+t)) else 0

def roundWire (size : ℕ) (q w : Vector) (j : Fin 6) :=
  roundPoly size q w (if j.val < 4 then j.val else j.val+1)

def lineEval (width : ℕ) (q : Vector) (x : M) :=
  ∑ j ∈ range (2^width), algebraMap M F (factors x width j) • q j

def opened (d : Description) (q : Vector) (u : ℕ) (i : Fin 4) :=
  lineEval (d.shape.n-2) q (node d (4*(u/4)+i.val))

theorem shared_leaf (q : Vector) (u v : ℕ) (same : u/4 = v/4) :
    opened d q u = opened d q v := by funext i; unfold opened; rw [same]

def extendAt {A : Type} [Zero A] {n : ℕ} (v : Fin n → A) (j : ℕ) :=
  if h : j < n then v ⟨j,h⟩ else 0

def inverse {L : Type} [Field L] (emb : M → L) (query : Fin (cfg).q → ℕ)
    (h : Fibres cfg L) : Fibres cfg L := fun j =>
  let i : Fin (cfg).q := ⟨j.val/4,by omega⟩
  let z := fibre d (query i)
  let atCh := fun k => extendAt h (4*i.val+k)
  let a := emb z.2 * atCh 1
  let b := emb z.1 * atCh 2
  let c := emb (z.1*z.2) * atCh 3
  match j.val%4 with
  | 0 => atCh 0 + a + b + c
  | 1 => atCh 0 - a + b - c
  | 2 => atCh 0 - a - b + c
  | _ => atCh 0 + a - b - c

variable (reg : Registered d) (a : Draw (cfgOf d) M F) (p : BlocksAt)
  (query : Fin (cfgOf d).q → ℕ)

def material (j : Fin (2^(cfg).n)) : F :=
  let k := scalar p.kappa
  let r := order reg j
  let mask := (verifierZk d (K := F)).weight a.alpha r
  (∑ i, pointWeight reg a i r * k^(1+i.val + if i.val < d.shape.nOpen then 0 else 1)) +
    mask * k^(1+d.shape.nOpen)

def batched (d : Description) (q : Column (cfgOf d) F × Column (cfgOf d) F) : Vector :=
  fun j =>
    let r : IOP.Row (cfgOf d) := rowOf (logicalIndex d j)
    (q.1 r,q.2 r)

def queryWeights (j : ℕ) : F :=
  ∑ i, scalar p.rho ^ i.val * algebraMap M F (factors (double (line d (query i))) ((cfg).n-4) j)

def step (v : Vector) (r : F) : Vector := fun j =>
  v (2*j) + r • (v (2*j+1) - v (2*j))

def atRound (v : Vector) : ℕ → Vector
  | 0 => v
  | i+1 => step (atRound v i) (scalar (p.cert i))

def certificate (size : ℕ) (v u : Vector) (i : ℕ) (k : Fin 2) : Pair :=
  let f := atRound p v i
  let g := atRound p u i
  let s := fun t : F => ∑ j ∈ range (size / 2^(i+1)), mul (step f t j) (step g t j)
  if k = 0 then s 0 else (2:F)⁻¹ • (s 2 - s 1 - s 1 + s 0)

def foldData (q : Column cfg F × Column cfg F) : FoldData cfg F :=
  let size := 2^(cfg).n
  let v := batched d q
  let u := fun j => (extendAt (material reg a p) j,(0:F))
  let v₁ := fold v (quad p.fold0)
  let u₁ := dual u (quad p.fold0)
  let v₂ := fold v₁ (quad p.fold1)
  let u₂ := dual u₁ (quad p.fold1)
  let final := fun j => u₂ j + (scalar p.lambda * queryWeights p query j,(0:F))
  { polys := fun i => if i = 0 then roundWire size v u else roundWire (size/4) v₁ u₁
    opened := fun i => opened d v₁ (query i)
    finalVector := fun j => v₂ j.val
    certificate := fun i => certificate p (size/16) v₂ final i.val }

def publicData : Public cfg M F where
  baseFibre := inverse (d := d) id query
  extFibre := inverse (d := d) (algebraMap M F) query
  fold := foldData reg a p query
  inverses i := hints d (query i)

def frame (x : Stream Rest) : Option (Frame d) := do
  let pts ← ood d p
  let qs := scanQueries d p
  if qs.accepted.length ≠ d.protocol.queries then none else
    let y := drawAt d p pts qs.accepted
    let read := fun i : Fin (cfg).q => qs.accepted.getD i.val 0
    some ⟨y,coins d x p,publicData reg y p read,read⟩

theorem rank_decision : rankGuard reg a (freeRow d) ↔ (tape reg a).toMaps.Guard :=
  (runs_columns reg a).trans ((columns_iff reg a).trans (guard_iff reg a))

theorem fold_input (q : Column cfg F × Column cfg F) (i : Fin (cfg).q) :
    ((publicData reg a p query).fold q).opened i =
      opened d (fold (batched d q) (scalar p.fold0.1,scalar p.fold0.2)) (query i) := rfl

#print axioms rank_decision
#print axioms shared_leaf
#print axioms fold_input
#print axioms frame
end SourceModel
end StarkGen.Zk.Prefix.Seeded
