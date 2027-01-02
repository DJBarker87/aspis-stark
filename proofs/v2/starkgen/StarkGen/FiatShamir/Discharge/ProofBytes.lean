import StarkGen.FiatShamir.Discharge.Predecessors
import P9.Packet
import StarkGen.Bytecode.AirOf

/-! Proof offsets and canonicality for the registered S1/S3 layout.
`Description` omits the eight magic bytes. The caller supplies them with
the AIR identifier. All slices below use a starting offset and a length.
The functions describe successful verification. Failure returns `none`. -/

open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

abbrev Hash := Bytes → Option Digest

def slice (x : Bytes) (start len : ℕ) := (x.drop start).take len

structure Layout where
  cols : ℕ
  firstRound : ℕ
  claimsRow : ℕ
  claimsPayload : ℕ
  semanticBytes : ℕ
  c1Point : ℕ
  c2Point : ℕ
  c1Leaf : ℕ
  c2Leaf : ℕ
  opening : ℕ
  ood : ℕ
  inactive : ℕ
  round0 : ℕ
  foldedRoot : ℕ
  round1 : ℕ
  finalMsg : ℕ
  openings : ℕ
  slot : ℕ → ℕ
  certificate : ℕ
  geometry : ℕ
  proofBytes : ℕ

/-- Bounds from Config::validate that exceed the precision of the wire
fields are implicit in Rust. Here the decoded integers are naturals. -/
def layout (d : Description) : Option Layout := do
  let s := d.shape
  let c := d.protocol
  let (s₀,s₁,s₂) := d.slotNodes
  guard (shapeOk s && protocolOk s c)
  guard (c.sumcheckDegree ≤ 255 ∧ c.oodMaxAttempts ≤ 255 ∧ c.queryBlocks ≤ 255 ∧
    s₀ ≤ 65535 ∧ s₁ ≤ 65535 ∧ s₂ ≤ 65535)
  let first := c.nCh
  let claims := 20 * (s.nOpen + 1) * s.nCols
  let sem := 32 + first*5 + 32 + 20 + s.n*(5 + 20*c.sumcheckDegree) + 5 + claims
  let a := 4*s.nBase + 20*s.nC1
  let b := 20*s.nC2
  let stride := 4*a + 4*b + 64 + 160 + 32
  let o := 16 + sem
  let i := o + 20*c.oodPoints*s.nCols
  let r₀ := i + 40
  let root := r₀ + 240
  let r₁ := root + 32
  let f := r₁ + 240
  let op := f + 40*2^(s.n-4)
  let nodes := op + c.queries*stride
  let slot := fun j : ℕ => nodes + 32 * ([s₀,s₁,s₂].take j).sum
  let cert := slot 3
  let geo := cert + 80*(s.n-4)
  return ⟨s.nCols, first, first+s.n, claims, sem, a, b, 4*a, 4*b, stride,
    o, i, r₀, root, r₁, f, op, slot, cert, geo, geo + 20*c.queries⟩

/-- Every little-endian word must be less than the M31 modulus. -/
def scanWordsCanonical (x : Bytes) : Bool :=
  x.length % 4 == 0 && (List.range (x.length / 4)).all fun i => decide (word x (4*i) < p)

def parseAndScan (d : Description) (magic : Bytes) (l : Layout) (x : Bytes) : Option Unit := do
  guard (magic.length = 8 ∧ x.length = l.proofBytes)
  guard (x.take 16 = magic ++ [d.domains.variant.toUInt8] ++ List.replicate 7 0)
  guard (scanWordsCanonical (slice x l.ood (l.foldedRoot-l.ood)))
  guard (scanWordsCanonical (slice x l.round1 (l.openings-l.round1)))
  let leaves := l.c1Leaf + l.c2Leaf
  for i in List.range d.protocol.queries do
    let pos := l.openings + i*l.opening
    guard (scanWordsCanonical (slice x pos leaves))
    guard (scanWordsCanonical (slice x (pos+leaves+64) 160))

def decodeFSlice (x : Bytes) (count : ℕ) : Option (List F) := do
  guard (x.length = 20*count)
  guard (scanWordsCanonical x)
  return (List.range count).map (readF x)

def encodeG (v : G) : Bytes :=
  (List.finRange 2).flatMap fun i =>
    (List.finRange 5).flatMap fun j => le32 (limbs v i j).val

def toG : F →+* G := AdjoinRoot.of (quadratic F)
def toF : M →+* F := AdjoinRoot.of quintic

local instance : NeZero p := ⟨prime_p.ne_zero⟩
local instance : NeZero (Fintype.card F) := ⟨Fintype.card_ne_zero⟩

/-- Five base-p digits in increasing order of significance. -/
def fieldEnum : Fin (Fintype.card F) ≃ F :=
  (finCongr (Nat.card_eq_fintype_card.symm.trans card_f)).trans
    ((finFunctionFinEquiv (n := 5) (m := p)).symm.trans
      ((Equiv.piCongrRight fun _ => (ZMod.finEquiv p).toEquiv).trans quinticBasis.symm))

def ordinarySampleF (b : Digest) : F := reduce fieldEnum b

def ordinarySampleG (lo hi : Digest) : G :=
  limbs.symm fun i => quinticBasis (if i.val = 0 then ordinarySampleF lo else ordinarySampleF hi)

def publicValue (d : Description) (x : Bytes) (i : ℕ) : F :=
  let off := ((d.pubs.take i).map fun t => if t == .ext then 20 else 4).sum
  match d.pubs[i]? with
  | none => 0
  | some .ext => readF (x.drop off) 0
  | _ => toF (word x off : M)

def publicBit (x : Bytes) (i : ℕ) : Bool := word x (4*i) == 1

def checkPublics (d : Description) (x : Bytes) : Option Unit := do
  guard (x.length = publicBytes d)
  guard (scanWordsCanonical x)
  for i in List.range d.pubs.length do
    if d.pubs[i]? == some .bit then guard (word x (4*i) ≤ 1)

/-- The evaluator receives just the ordinary openings. The extra mask
opening and the last challenge enter the terminal check in readSemantic. -/
def evaluate (d : Description) (pub : List Bytes) (claims alpha ch : List F) : Option F := do
  checkPublics d pub.flatten
  guard (claims.length = d.shape.nOpen * d.shape.nCols ∧
    alpha.length = d.shape.n ∧ ch.length = d.protocol.nCh)
  return result d (termEnv (publicValue d pub.flatten) (publicBit pub.flatten)
    (AdjoinRoot.root quintic) d.shape.n (fun i => ch.getD i 0)
    (fun i => alpha.getD i.val 0) (fun i j => claims.getD (i*d.shape.nCols+j) 0))

def seedInput (d : Description) (airId : Digest) (pub : List Bytes) (root : Bytes) : Bytes :=
  d.domains.seed.map Nat.toUInt8 ++ [1] ++ octets airId ++ le32 pub.flatten.length ++
    pub.flatten ++ root

def seed (d : Description) (airId : Digest) (pub : List Bytes) (root : Bytes)
    (hash : Hash) : Option Digest := do
  guard (pub.length ≤ 12 ∧ d.seedLen ≤ 160)
  hash (seedInput d airId pub root)

theorem seed_frame (d : Description) (airId root : Digest) (pub : List Bytes)
    (hp : pub.flatten.length = publicBytes d) :
    isSeed d (.bound airId) (seedInput d airId pub (octets root)) := by
  unfold seedInput
  rw [hp]
  constructor
  · simp only [List.length_append, List.length_map, List.length_singleton, octets_length,
      le32_length, hp, seedLenOf, boundSeedSize, Description.seedLen]
    omega
  · change ((seedPrefix d (.bound airId) ++ pub.flatten ++ octets root).take
      (seedPrefix d (.bound airId)).length) = _
    rw [List.append_assoc, List.take_left]

def parseRecord (d : Description) (row : ℕ) (record : Bytes) : Option Bytes := do
  let (tag, size) ← semShape d row
  guard (record.length = 5+size ∧ record.take 5 = [tag] ++ le32 size)
  return record.drop 5

theorem record_frame {d : Description} {row : ℕ} {record payload : Bytes}
    (h : parseRecord d row record = some payload) (s : Digest) :
    semFramed d (semanticInput s row record) row := by
  unfold parseRecord at h
  cases hs : semShape d row with
  | none => simp [hs] at h
  | some pair =>
    obtain ⟨tag, size⟩ := pair
    have good : record.length = 5+size ∧ record.take 5 = [tag] ++ le32 size := by
      by_contra hn
      simp only [List.cons_append, List.nil_append] at hn
      simp [hs, guard, hn] at h
    refine ⟨tag, size, hs, ?_, ?_⟩
    · simp [semanticInput, octets_length, good.1]
      omega
    · unfold semanticInput
      rw [← octets_length s, List.drop_left]
      simp only [List.cons_append, List.nil_append, List.take_succ_cons, good.2]

#print axioms fieldEnum
#print axioms seed_frame
#print axioms record_frame

end StarkGen.FiatShamir.Discharge.Rust
