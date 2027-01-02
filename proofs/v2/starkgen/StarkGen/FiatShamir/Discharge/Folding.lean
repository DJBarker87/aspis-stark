import StarkGen.FiatShamir.Discharge.Semantic
import P9.Node
import P9.Absorption

/-! The two propagation rounds and the first residual check. Values of
type G in the Rust implementation are pairs of quintics. Calculations
below take place in the corresponding extension field. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

open V2.ZK.Honest.Trial.Domain (power rev)
open V2.Sound.RO.Exchange.Strict.Sequential (fourth)

/-- Domain formula of domain.rs, before factoring into lookup tables. -/
def fibrePoint (L u : ℕ) : M × M :=
  power (2^(30-L) + 2^(32-L)*rev (L-2) u)

def doubleX {K : Type} [Field K] (x : K) := 2*x^2 - 1

structure Geometry where
  inverses : List (List M)
  lineZ : List M

def checkedGeometry (d : Description) (qs : List ℕ) (hints : Bytes) : Option Geometry := do
  let n := d.protocol.queries
  let L := d.shape.n + d.protocol.logBlowup
  guard (hints.length = n*20 ∧ qs.length = n)
  let rows ← (List.range n).mapM fun i => do
    let u := qs.getD i 0
    guard (u < 2^(L-2))
    let (cx,cy) := fibrePoint L u
    let lx := doubleX (fibrePoint L (u/4*4)).1
    let ly := doubleX (fibrePoint L (u/4*4+3)).1
    let z := doubleX lx
    let inv ← [cx,cy,lx,ly,z].zipIdx.mapM fun (v,k) => do
      let w := word hints (20*i + 4*k)
      guard (w < p ∧ (w:M)*v = 1)
      return (w:M)
    return (inv,z)
  return ⟨rows.map Prod.fst, rows.map Prod.snd⟩

def powersF (x : F) (n : ℕ) := (List.range n).map fun k => x^k

structure Projected where
  circle : List F
  line : List (F × F)

def projected (w : List F) (geo : Geometry) : Projected :=
  let ix := fun i k => toF ((geo.inverses.getD i []).getD k 0)
  let r := fun i => w.getD i 0 / 4
  let is := List.range w.length
  ⟨(List.range 4).flatMap fun k => is.map fun i =>
    r i * [1, ix i 1, ix i 0, ix i 0 * ix i 1].getD k 0,
   is.map fun i => (r i,r i * ix i 4)⟩

def colValue (d : Description) (l : Layout) (q : Bytes) (j k : ℕ) : F :=
  let b := d.shape.nBase
  let h := d.shape.nC2
  if j < b then toF (word q (k*l.c1Point+4*j) : M)
  else if j < b+h then readF (q.drop (l.c1Leaf+k*l.c2Point)) (j-b)
  else readF (q.drop (k*l.c1Point+4*b)) (j-(b+h))

def channels4 {K : Type} [Field K] (a b c d x y : K) : Fin 4 → K :=
  ![a+b+(c+d), (a-b)*x+(d-c)*y, a+b-(c+d), (a-b)*x-(d-c)*y]

def jointBaseG (d : Description) (l : Layout) (openings : Bytes) (g : List G)
    (circle : List F) : Fin 4 → G :=
  let n := d.protocol.queries
  fun k =>
    let val := fun j => ∑ i ∈ Finset.range n,
      let v := colValue d l (slice openings (i*l.opening) l.opening) j
      channels4 (v 0) (v 1) (v 2) (v 3) 1 1 k * circle.getD (k.val*n+i) 0
    toG (val 0) + ∑ j ∈ Finset.range (l.cols-1), g.getD (j+1) 0 * toG (val (j+1))

def cubicG (x : G) (v : Fin 4 → G) := ((v 3*x + v 2)*x + v 1)*x + v 0

def lineSumsAndCubicG (l : Layout) (openings : Bytes) (qs : List ℕ) (geo : Geometry)
    (w : List F) (line : List (F × F)) (fold : G × G) (merged : Fin 4 → G) : G × G × G :=
  let v := fun i => readG (openings.drop (i*l.opening+l.c1Leaf+l.c2Leaf+64))
  let scale := fun i k => toG (toF ((geo.inverses.getD i []).getD k 0))
  let out := fun k : Fin 4 => ∑ i ∈ Finset.range qs.length,
    let r := line.getD i (0,0)
    channels4 (v i 0) (v i 1) (v i 2) (v i 3) (scale i 2) (scale i 3) k *
      toG (if k.val < 2 then r.1 else r.2)
  (cubicG fold.1 merged,
    ∑ i ∈ Finset.range qs.length, v i (qs.getD i 0 % 4) * toG (w.getD i 0),
    cubicG fold.2 out)

/-- The payment polynomial has the same six wire coefficients for all shapes. -/
def finishRelationRoundG (x : Bytes) (alpha claim : G) : G :=
  (foldRound x claim).val.eval alpha

theorem fold_boundary (x : Bytes) (claim : G) :
    IOP.foldIn (foldRound x claim).val = claim := by
  have hm : (4:M) ≠ 0 := by decide
  have hf : (4:F) ≠ 0 := fun e => hm (toF.injective (by rw [map_ofNat, map_zero, e]))
  exact fourth (fun e => hf (toG.injective (by rw [map_ofNat, map_zero, e]))) x claim

theorem both_folds (a b : Bytes) (claim alpha : G) :
    IOP.foldIn (foldRound a claim).val = claim ∧
    IOP.foldIn (foldRound b (finishRelationRoundG a alpha claim)).val =
      (foldRound a claim).val.eval alpha :=
  ⟨fold_boundary _ _, fold_boundary _ _⟩

#print axioms checkedGeometry
#print axioms jointBaseG
#print axioms lineSumsAndCubicG
#print axioms both_folds

end StarkGen.FiatShamir.Discharge.Rust
