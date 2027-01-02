import StarkGen.FiatShamir.Discharge.Folding

/-! Final sumcheck and weights for ordinary AIRs with disabled masking.
All table indices within a pair run from the low bit to the high bit. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def finalRoundsG (hash : Hash) (s : Digest) (cert : Bytes) (start : G) (n : ℕ) :
    Option (G × Digest × List F) := do
  let mut current := start
  let mut state := s
  let mut rs := []
  for i in List.range n do
    let x := slice cert (80*i) 80
    guard (x.length = 80)
    guard (scanWordsCanonical x)
    let c₀ := readG x 0
    let c₂ := readG x 1
    let (r,next) ← scalarF hash state (50+i) x
    let c₁ := current - c₀ - c₀ - c₂
    current := (c₂*toG r + c₁)*toG r + c₀
    state := next
    rs := rs ++ [r]
  return (current,state,rs)

abbrev Digit := Fin 4 → F

def equalityTables (r : List F) : List F × List Digit :=
  let digits := (List.range (r.length/2)).map fun i =>
    let a := r.getD (2*i) 0
    let b := r.getD (2*i+1) 0
    ![1-a-b+a*b,a-a*b,b-a*b,a*b]
  let eq := r.foldl (fun t z => t.map (fun a => a-a*z) ++ t.map (· * z)) [1]
  (eq,digits)

def finalMessageAtG (x : Bytes) (eq : List F) : G :=
  ∑ i ∈ Finset.range eq.length, readG x i * toG (eq.getD i 0)

def queryWeightMlePairs (geo : Geometry) (r : List F) (digits : List Digit) (w : List F) : F :=
  ∑ i ∈ Finset.range w.length, w.getD i 0 *
    ∏ j ∈ Finset.range digits.length,
      let node := (doubleX^[2*j+1]) (geo.lineZ.getD i 0)
      let a := toF (node-1)
      let b := toF (doubleX node-1)
      1 + r.getD (2*j) 0*a + r.getD (2*j+1) 0*b + digits.getD j 0 3*a*b

structure PointWeights where
  levels : ℕ
  wide : List (List Digit)

def pointWeights (d : Description) (z : List (F × F)) : PointWeights :=
  let levels := d.shape.n / 2
  ⟨levels, z.map fun pt => (List.range levels).map fun i =>
    let x := if i = 0 then pt.2 else (doubleX^[2*i-1]) pt.1
    let y := if i = 0 then pt.1 else doubleX x
    ![1,x,y,x*y]⟩

def scaleG (q : List F) (tau : ℕ) (a : G) : G :=
  let x := toG (q.getD (q.length-1-2*tau) 0)
  let y := toG (q.getD (q.length-2-2*tau) 0)
  let lo := (a^3-1)*x+1
  let hi := (a-a^2)*x+a^2
  (hi-lo)*y + lo

def openingPoint (o : Opening) (alpha : List F) : List F :=
  List.ofFn (openPt alpha.length o fun i => alpha.getD i.val 0)

def openingTerm (d : Description) (alpha : List F) (fold : G × G) (r : List F)
    (kappa : F) (j : ℕ) : G :=
  let q := openingPoint (d.openingAt j) alpha
  let tau := fun k => d.shape.tau.getD k 0
  let prod := ∏ i ∈ Finset.range r.length,
    let x := q.getD (d.shape.n-1-2*tau (2+i/2)-i%2) 0
    let t := r.getD i 0
    1-t+x*(2*t-1)
  scaleG q (tau 0) fold.1 * scaleG q (tau 1) fold.2 * toG (prod*kappa^(1+j))

/-- Matrix contribution of an OOD point. -/
def wideTerm (wf : List Digit) (digits : List Digit) (u v : Fin 4) : F :=
  wf.getD 0 0 u * wf.getD 1 0 v *
    ∏ i ∈ Finset.range digits.length, ∑ k : Fin 4, digits.getD i 0 k * wf.getD (i+2) 0 k

def perm (i : Fin 4) : ℕ := ![0,3,2,1] i

/-- The Rust accumulator starts at zero for AirWeights::Disabled.
The mask slot still contributes to the exponents of the OOD points.
Shared XOR factors are expanded independently. -/
def atTableG (pw : PointWeights) (d : Description) (alpha : List F) (fold : G × G)
    (kappa : F) (r _eq : List F) (digits : List Digit) : G :=
  let m := fun u v => ∑ j ∈ Finset.range d.protocol.oodPoints,
    kappa^(1+(d.shape.nOpen+1)+j) * wideTerm (pw.wide.getD j []) digits u v
  let wide := ∑ v : Fin 4, fold.2^perm v *
    ∑ u : Fin 4, fold.1^perm u * toG (m u v)
  let opens := ∑ j ∈ Finset.range d.shape.nOpen, openingTerm d alpha fold r kappa j
  (wide + opens) / 16

theorem quadratic_boundary {K : Type} [Field K] (a b c : K) :
    let eval := fun r : K => (c*r+(b-a-a-c))*r+a
    eval 0 + eval 1 = b := by
  dsimp
  ring

theorem pair_product {K : Type} [Field K] (x y a b : K) :
    1+x*a+y*b+x*y*a*b = (1+x*a)*(1+y*b) := by ring

#print axioms finalRoundsG
#print axioms atTableG
#print axioms queryWeightMlePairs
#print axioms quadratic_boundary
#print axioms pair_product

end StarkGen.FiatShamir.Discharge.Rust
