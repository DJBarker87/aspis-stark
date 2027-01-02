import StarkGen.FiatShamir.Discharge.Weights
import StarkGen.FiatShamir.Discharge.Trees

/-! Successful execution of verify_inner at d13ac37aa2b with AIR-bound
seed, registered layout, and AirWeights::Disabled. The caller fixes
the AIR identifier and proof magic. The public input consists of up to
twelve byte slices. Acceptance requires every oracle read in the trace. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust


/-- Data already read by the verifier and used to extract a witness. -/
structure Receipt where
  first : Digest
  second : Digest
  folded : Digest
  affine : List G
  alpha : G
  beta : G
  final : Bytes

abbrev TableWeight := PointWeights → Description → List F → G × G → F →
  List F → List F → List Digit → G

def checkedRows (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (l : Layout) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option (List ℕ × Receipt) := do
  let sem := slice proof 16 l.semanticBytes
  let out ← readSemanticFrom l d start pub sem hash
  let record := sem.drop (l.semanticBytes - (5+l.claimsPayload))
  let (state,z) ← sampleOOD d out.state l.claimsRow record hash
  let roots := (digest sem 0, digest sem (32+5*d.protocol.preC2+5))
  let ood := slice proof l.ood (l.inactive-l.ood)
  let boundary := slice proof l.inactive 40
  let round₀ := slice proof l.round0 240
  let round₁ := slice proof l.round1 240
  let msg := slice proof l.finalMsg (l.openings-l.finalMsg)
  let initial ← hash (newInput (d.domains.opening.map Nat.toUInt8) d.domains.variant.toUInt8 state)
  let (g,s₁) ← sampleAffineG hash initial 30 ood l.cols
  let (kappa,s₂) ← scalarF hash s₁ 31 boundary
  let (a,s₃) ← scalarG hash s₂ 32 round₀
  let (b,s₄) ← scalarG hash s₃ 33 (slice proof l.foldedRoot 272)
  let (qs,s₅) ← queries hash s₄ d 34 msg
  let (rho,openingState) ← scalarF hash s₅ 35 []
  let claim := batchClaim d g out.values ood (readG boundary 0) kappa
  let geo ← checkedGeometry d qs (proof.drop l.geometry)
  let w := powersF rho d.protocol.queries
  let openings := slice proof l.openings (l.slot 0-l.openings)
  let proj := projected w geo
  let merged := jointBaseG d l openings g proj.circle
  let (lhs₁,rhs₁,rhs₂) := lineSumsAndCubicG l openings qs geo w proj.line (a,b) merged
  guard (lhs₁ = rhs₁)
  let claim₀ := finishRelationRoundG round₀ a claim
  let claim₁ := finishRelationRoundG round₁ b claim₀
  let (lam,s₆) ← scalarF hash openingState 49 (encodeG claim₁ ++ encodeG rhs₂)
  let cert := slice proof l.certificate (l.geometry-l.certificate)
  let (current,_,r) ← finalRoundsG hash s₆ cert (claim₁+rhs₂*toG lam) (d.shape.n-4)
  let (eq,digits) := equalityTables r
  let f := finalMessageAtG msg eq
  let weights := pointWeights d z
  let wt := table weights d out.alpha (a,b) kappa r eq digits
  let query := queryWeightMlePairs geo r digits w
  guard (f * (wt + toG (query*lam)) = current)
  return (qs,⟨roots.1, roots.2, digest proof l.foldedRoot, g, a, b, msg⟩)

def verifyWith (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option Receipt := do
  let l ← layout d
  parseAndScan d magic l proof
  let (qs,r) ← checkedRows d start table l pub proof hash
  mergedMerkle d l proof qs (r.first,r.second) r.folded hash
  return r

theorem verified {d : Description} {start : Bytes → Hash → Option Digest}
    {table : TableWeight} {magic : Bytes} {pub : List Bytes} {x : Bytes} {hash : Hash} {r : Receipt}
    (h : verifyWith d start table magic pub x hash = some r) :
    ∃ l qs, layout d = some l ∧ parseAndScan d magic l x = some () ∧
      checkedRows d start table l pub x hash = some (qs,r) ∧
      mergedMerkle d l x qs (r.first,r.second) r.folded hash = some () := by
  unfold verifyWith at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨l,hl,_,hs,⟨qs,r'⟩,hc,_,hm,he⟩ := h
  have e : r' = r := Option.some.inj he
  subst r'
  exact ⟨l,qs,hl,hs,hc,hm⟩

def verifyReport (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes) :=
  verifyWith d (seed d airId pub) atTableG magic pub

def verifyInner (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) : Option Unit :=
  (verifyReport d airId magic pub proof hash).map fun _ => ()

/-- Ordinary mode. Registration and scope are predicates on d supplied
by the registration theorem. They are independent of the proof bytes. -/
def Accepts (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (trace : List (Bytes × Digest)) : Prop :=
  d.masked = false ∧ d.protocol.zk = true ∧
    verifyInner d airId magic pub proof (fun x => trace.lookup x) = some ()

theorem accepts_report {d : Description} {id : Digest} {magic proof : Bytes}
    {pub : List Bytes} {trace : List (Bytes × Digest)} (h : Accepts d id magic pub proof trace) :
    ∃ data, verifyReport d id magic pub proof (fun x => trace.lookup x) = some data := by
  have hs := h.2.2
  unfold verifyInner at hs
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨r,hr,_⟩ := hs
  exact ⟨r,hr⟩

/-- The header check is necessary on every accepted trace. -/
theorem accepts_scan {d : Description} {id : Digest} {magic proof : Bytes}
    {pub : List Bytes} {trace : List (Bytes × Digest)}
    (h : Accepts d id magic pub proof trace) :
    ∃ l, layout d = some l ∧ parseAndScan d magic l proof = some () := by
  obtain ⟨_,hs⟩ := accepts_report h
  obtain ⟨l,_,hl,hp,_⟩ := verified hs
  exact ⟨l,hl,hp⟩

#print axioms verified
#print axioms Accepts
#print axioms accepts_report
#print axioms accepts_scan

end StarkGen.FiatShamir.Discharge.Rust
