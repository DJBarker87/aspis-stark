import StarkGen.FiatShamir.Discharge.Acceptance

/-! The draws and arithmetic tests returned by a successful checkedRows,
with the two round payloads and the certificate taken from the same proof. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem checked_guard {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  by_contra hn
  simp [guard,hn] at h

theorem execution_rows {d : Description} {start : Bytes → Hash → Option Digest}
    {table : TableWeight} {l : Layout} {pub : List Bytes} {proof : Bytes}
    {hash : Hash} {qs : List ℕ} {r : Receipt}
    (h : checkedRows d start table l pub proof hash = some (qs,r)) :
    let sem := slice proof 16 l.semanticBytes
    let ood := slice proof l.ood (l.inactive-l.ood)
    let boundary := slice proof l.inactive 40
    let round₀ := slice proof l.round0 240
    let cert := slice proof l.certificate (l.geometry-l.certificate)
    ∃ out state z initial s₁ κ s₂ s₃ s₄ s₅ ρ openingState geo lam s₆ current last rs,
      readSemanticFrom l d start pub sem hash = some out ∧
      sampleOOD d out.state l.claimsRow (sem.drop (l.semanticBytes - (5+l.claimsPayload))) hash =
        some (state,z) ∧
      r.first = digest sem 0 ∧ r.second = digest sem (32+5*d.protocol.preC2+5) ∧
      r.folded = digest proof l.foldedRoot ∧ r.final = slice proof l.finalMsg (l.openings-l.finalMsg) ∧
      hash (newInput (d.domains.opening.map Nat.toUInt8) d.domains.variant.toUInt8 state) = some initial ∧
      sampleAffineG hash initial 30 ood l.cols = some (r.affine,s₁) ∧
      scalarF hash s₁ 31 boundary = some (κ,s₂) ∧
      scalarG hash s₂ 32 round₀ = some (r.alpha,s₃) ∧
      scalarG hash s₃ 33 (slice proof l.foldedRoot 272) = some (r.beta,s₄) ∧
      queries hash s₄ d 34 r.final = some (qs,s₅) ∧
      scalarF hash s₅ 35 [] = some (ρ,openingState) ∧
      checkedGeometry d qs (proof.drop l.geometry) = some geo ∧
      let x := slice proof l.openings (l.slot 0-l.openings)
      let w := powersF ρ d.protocol.queries
      let proj := projected w geo
      let sums := lineSumsAndCubicG l x qs geo w proj.line (r.alpha,r.beta)
        (jointBaseG d l x r.affine proj.circle)
      let claim := batchClaim d r.affine out.values ood (readG boundary 0) κ
      let claim₁ := finishRelationRoundG (slice proof l.round1 240) r.beta
        (finishRelationRoundG round₀ r.alpha claim)
      sums.1 = sums.2.1 ∧
      scalarF hash openingState 49 (encodeG claim₁ ++ encodeG sums.2.2) = some (lam,s₆) ∧
      finalRoundsG hash s₆ cert (claim₁+sums.2.2*toG lam) (d.shape.n-4) = some (current,last,rs) ∧
      let digits := (equalityTables rs).2
      let eq := (equalityTables rs).1
      finalMessageAtG r.final eq *
        (table (pointWeights d z) d out.alpha (r.alpha,r.beta) κ rs eq digits +
          toG (queryWeightMlePairs geo rs digits w * lam)) = current := by
  unfold checkedRows at h
  obtain ⟨out,sem,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨state,z⟩,ood,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨initial,init,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨g,s₁⟩,aff,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨κ,s₂⟩,kappa,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,s₃⟩,alpha,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,s₄⟩,beta,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨us,s₅⟩,indices,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ρ,openingState⟩,rho,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨geo,geom,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,check,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨lam,s₆⟩,batch,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨current,last,rs⟩,loop,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,final,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact ⟨out,state,z,initial,s₁,κ,s₂,s₃,s₄,s₅,ρ,openingState,geo,lam,s₆,current,last,rs,
    sem,ood,rfl,rfl,rfl,rfl,init,aff,kappa,alpha,beta,indices,rho,geom,checked_guard check,
    batch,loop,checked_guard final⟩

#print axioms execution_rows
end StarkGen.FiatShamir.Discharge.Rust
