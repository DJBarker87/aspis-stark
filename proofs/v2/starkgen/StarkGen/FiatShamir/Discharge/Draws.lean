import StarkGen.FiatShamir.Discharge.ProofBytes

/-! Transcript reads on a partial oracle. A missing hash reply stops the
run, including on any rejected OOD attempt and discarded query draw. -/

open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust


def scalarF (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) : Option (F × Digest) := do
  let a ← hash (absorbInput s r payload)
  let b ← hash (octets a ++ [1])
  let next ← hash (octets a ++ [2])
  return (ordinarySampleF b, next)

def scalarG (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) : Option (G × Digest) := do
  let a ← hash (absorbInput s r payload)
  let lo ← hash (octets a ++ [1, 0])
  let hi ← hash (octets a ++ [1, 1])
  let next ← hash (octets a ++ [2])
  return (ordinarySampleG lo hi, next)

def sampleAffineG (hash : Hash) (s : Digest) (r : ℕ) (payload : Bytes) (cols : ℕ) :
    Option (List G × Digest) := do
  let a ← hash (absorbInput s r payload)
  let tail ← (List.range (cols-1)).mapM fun j => do
    let lo ← hash (octets a ++ [1, (j+1).toUInt8, 0])
    let hi ← hash (octets a ++ [1, (j+1).toUInt8, 1])
    return ordinarySampleG lo hi
  let next ← hash (octets a ++ [2])
  return (1 :: tail, next)

def circlePoint (t : F) : Option (F × F) := do
  guard (t ∉ Record.excluded ∧ 1 + t^2 ≠ 0)
  return ((1-t^2)/(1+t^2), 2*t/(1+t^2))

/-- Retry the point decoder at successive counters, retaining the successful
counter for the transcript advance. A missing block ends the run. -/
def retry {X Y : Type} (read : ℕ → Option X) (decode : X → Option Y) :
    ℕ → ℕ → Option (Y × UInt8)
  | 0, _ => none
  | fuel+1, c => do
    let b ← read c
    match decode b with
    | none => retry read decode fuel (c+1)
    | some pt => return (pt, c.toUInt8)

def drawOOD (hash : Hash) (a : Digest) (j : ℕ) :
    ℕ → ℕ → Option ((F × F) × UInt8) :=
  retry (fun c => hash (octets a ++ [1,j.toUInt8,c.toUInt8]))
    (circlePoint ∘ ordinarySampleF)

def sampleOOD (d : Description) (s : Digest) (row : ℕ) (record : Bytes) (hash : Hash) :
    Option (Digest × List (F × F)) := do
  let a ← hash (semanticInput s row record)
  let hits ← (List.range d.protocol.oodPoints).mapM fun j =>
    drawOOD hash a j d.protocol.oodMaxAttempts 0
  let z := hits.map Prod.fst
  guard z.Nodup
  let next ← hash (octets a ++ (2 :: hits.map Prod.snd))
  return (next, z)

theorem point_parameter {t x y : F} (h : circlePoint t = some (x,y)) :
    t ∉ Record.excluded ∧ y = t * (1+x) ∧ 1+x ≠ 0 := by
  by_cases hg : t ∉ Record.excluded ∧ 1 + t^2 ≠ 0
  · simp [circlePoint, guard, hg] at h
    obtain ⟨rfl, rfl⟩ := h
    have hn := hg.2
    have two : (2:F) ≠ 0 := by
      have hm : (2:M) ≠ 0 := by decide
      exact fun e => hm (toF.injective (by rw [map_ofNat, map_zero, e]))
    refine ⟨hg.1, ?_, ?_⟩
    · field_simp
      ring
    · intro he
      field_simp at he
      apply two
      linear_combination he
  · simp [circlePoint, guard, hg] at h

/-- The inner loop tests the stopping conditions before reading a word.
If the eighth word fills the sample, the outer loop can still take a
further block and advance before the next test. -/
def scanBlock (nq draws levels : ℕ) (block : Digest) :
    ℕ → ℕ → List ℕ → ℕ → List ℕ × ℕ × Bool
  | 0, _, acc, used => (acc, used, false)
  | fuel+1, i, acc, used =>
    if acc.length = nq ∨ used = draws then (acc, used, true)
    else
      let v := word (octets block) (4*i) % 2^levels
      scanBlock nq draws levels block fuel (i+1)
        (if v ∈ acc then acc else acc ++ [v]) (used+1)

def queryLoop (d : Description) (hash : Hash) :
    ℕ → Digest → List ℕ → ℕ → Option (List ℕ × Digest)
  | 0, s, acc, _ => some (acc,s)
  | fuel+1, s, acc, used => do
    let b ← hash (octets s ++ [1])
    let next ← hash (octets s ++ [2])
    let (xs, count, done) := scanBlock d.protocol.queries d.protocol.queryDraws
      (d.shape.n + d.protocol.logBlowup - 2) b 8 0 acc used
    if done then return (xs, next)
    else queryLoop d hash fuel next xs count

def queries (hash : Hash) (s : Digest) (d : Description) (row : ℕ) (payload : Bytes) :
    Option (List ℕ × Digest) := do
  let a ← hash (absorbInput s row payload)
  let (xs, next) ← queryLoop d hash d.protocol.queryBlocks a [] 0
  guard (xs.length = d.protocol.queries)
  return (xs,next)

theorem scan_distinct (nq draws levels : ℕ) (b : Digest) (fuel i : ℕ) (xs : List ℕ)
    (used : ℕ) (h : xs.Nodup) : (scanBlock nq draws levels b fuel i xs used).1.Nodup := by
  induction fuel generalizing i xs used with
  | zero => exact h
  | succ fuel ih =>
    rw [scanBlock]
    split
    · exact h
    · apply ih
      split
      · exact h
      · rename_i hv
        simp [List.nodup_append, h]
        exact fun a ha eq => hv (eq ▸ ha)

#print axioms point_parameter
#print axioms scan_distinct

end StarkGen.FiatShamir.Discharge.Rust
