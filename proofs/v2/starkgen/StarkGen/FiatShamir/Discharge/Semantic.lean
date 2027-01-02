import StarkGen.FiatShamir.Discharge.Draws

/-! The semantic rows and the batching of set-major claims at d13ac37aa2b.
The S1 mask slot is present even with disabled masking weights. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust


def roundEval (x : Bytes) (deg : ℕ) (running alpha : F) : Option F := do
  guard (2 ≤ deg)
  let cs ← decodeFSlice x deg
  let c₀ := cs.getD 0 0
  let c₁ := running - (2*c₀ + cs.tail.sum)
  return (c₀ :: c₁ :: cs.tail).foldr (fun c a => c + alpha*a) 0

def readRow (l : Layout) (d : Description) (r : ℕ) (sem : Bytes) (pos : ℕ)
    (hash : Hash) (state : Digest) (running : F) : Option (ℕ × Digest × F × F) := do
  let (_,size) ← semShape d r
  let stop := pos+5+size
  guard (stop ≤ sem.length)
  let record := slice sem pos (5+size)
  let payload ← parseRecord d r record
  let a ← hash (semanticInput state r record)
  let b ← hash (octets a ++ [1])
  let sample := ordinarySampleF b
  let next ← hash (octets a ++ [2])
  let total ← if r < l.firstRound then do
      if r+1 = l.firstRound then
        guard (scanWordsCanonical payload)
        pure (readF payload 0)
      else pure running
    else roundEval payload d.protocol.sumcheckDegree running sample
  return (stop,next,sample,total)

structure SemanticOut where
  alpha : List F
  values : List F
  challenges : List F
  state : Digest

def readSemanticFrom (l : Layout) (d : Description) (start : Bytes → Hash → Option Digest) (pub : List Bytes)
    (sem : Bytes) (hash : Hash) : Option SemanticOut := do
  guard (sem.length = l.semanticBytes)
  let initial ← start (sem.take 32) hash
  let mut state := initial
  let mut pos := 32
  let mut running : F := 0
  let mut draws : List F := []
  for row in List.range l.claimsRow do
    let (stop, next, sample, total) ← readRow l d row sem pos hash state running
    state := next
    pos := stop
    running := total
    draws := draws ++ [sample]
  let challenges := draws.take l.firstRound
  let alpha := draws.drop l.firstRound
  let payload ← parseRecord d l.claimsRow (sem.drop pos)
  let values ← decodeFSlice payload ((d.shape.nOpen+1)*l.cols)
  let n := d.shape.nOpen*l.cols
  let c ← evaluate d pub (values.take n) alpha challenges
  guard (running = values.getD (n+d.protocol.maskCol) 0 + challenges.getD (l.firstRound-1) 0 * c)
  return ⟨alpha, values, challenges, state⟩

def readSemantic (l : Layout) (d : Description) (airId : Digest) (pub : List Bytes)
    (sem : Bytes) (hash : Hash) : Option SemanticOut :=
  readSemanticFrom l d (seed d airId pub) pub sem hash

def batchClaim (d : Description) (g : List G) (values : List F) (ood : Bytes)
    (boundary : G) (kappa : F) : G :=
  let h := fun j =>
    let ends := (List.range d.protocol.oodPoints).map fun k => readF ood (k*g.length+j)
    let opens := (List.range (d.shape.nOpen+1)).map fun k => values.getD (k*g.length+j) 0
    (opens ++ ends).foldr (fun c a => c + kappa*a) 0
  let rest := (List.range (g.length-1)).map fun i => g.getD (i+1) 0 * toG (h (i+1))
  boundary + toG kappa * (toG (h 0) + rest.sum)

/-- The omitted linear coefficient enforces the boundary at 0 and 1. -/
theorem round_boundary {K : Type} [Field K] (cs : List K) (c₀ running : K) :
    let eval := fun x : K =>
      (c₀ :: (running - (2*c₀ + cs.sum)) :: cs).foldr (fun c a => c+x*a) 0
    eval 0 + eval 1 = running := by
  have h : cs.foldr (fun c a => c + a) 0 = cs.sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [List.foldr_cons, ih, List.sum_cons]
  simp only [List.foldr_cons, zero_mul, add_zero, one_mul, h]
  ring

#print axioms readSemantic
#print axioms batchClaim
#print axioms round_boundary

end StarkGen.FiatShamir.Discharge.Rust
