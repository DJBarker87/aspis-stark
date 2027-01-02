import StarkGen.FiatShamir.Discharge.WireDecision

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)

def Played (pub : List Bytes) (roots : GenRoots Bytes X₀) (w : StarkGen.IOP.Coins c D₀ excluded)
    (a : Test → ℕ → Bytes) : Prop :=
  ∃ (st : ℕ → Digest) (body records : ℕ → Bytes) (sample : ℕ → F) (idx : ℕ → Fin N)
    (seedId oodId foldId queryId : Fin N) (claimRecord : Bytes)
    (state initial s₁ s₂ s₃ s₄ s₅ openingState s₆ last : Digest) (g : List G)
    (κ : F) (α β : G) (ρ lam : F) (t : Fin d.protocol.oodPoints → Outside excluded)
    (q : OrderedSample c I) (qs : List ℕ) (rs : Fin (d.shape.n-4) → F)
    (claims ood boundary round₀ round₁ final batch cert : Bytes) (current start : G),
    let input := seedPrefix d fmt ++ pub.flatten ++ octets roots.first.digest
    let row := 2*d.shape.n+7
    pub.flatten.length = publicBytes d ∧
    isSeed d fmt input ∧ Produced v seedId input (st 0) ∧
    semSteps v st body sample records idx ∧
    parseRecord d row claimRecord = some claims ∧
    Produced v oodId (semanticInput (st row) row claimRecord) (v.offers oodId) ∧
    (∀ j, outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts
      ((v.calls oodId).2 .ood j) = some (t j)) ∧
    sampleOOD d (st row) row claimRecord (fun k => z.lookup k) =
      some (state,List.ofFn (parameter ∘ t)) ∧
    z.lookup (openingPrefix d ++ octets state) = some initial ∧
    openShape d 30 = some ood.length ∧ openShape d 31 = some boundary.length ∧
    openShape d 32 = some round₀.length ∧ openShape d 33 = some round₁.length ∧
    openShape d 34 = some final.length ∧ openShape d 49 = some batch.length ∧
    cert.length = 80*(d.shape.n-4) ∧
    sampleAffineG (fun k => z.lookup k) initial 30 ood (cfgOf d).cols = some (g,s₁) ∧
    scalarF (fun k => z.lookup k) s₁ 31 boundary = some (κ,s₂) ∧
    scalarG (fun k => z.lookup k) s₂ 32 round₀ = some (α,s₃) ∧
    scalarG (fun k => z.lookup k) s₃ 33 round₁ = some (β,s₄) ∧
    Produced v foldId (absorbInput s₃ 33 round₁) (v.offers foldId) ∧
    queries (fun k => z.lookup k) s₄ d 34 final = some (qs,s₅) ∧
    Produced v queryId (absorbInput s₄ 34 final) (v.offers queryId) ∧
    chooseOrdered (cfgOf d) d.protocol.queryDraws ((v.calls queryId).2 .queries (0 : Fin 1)) = some q ∧
    scalarF (fun k => z.lookup k) s₅ 35 [] = some (ρ,openingState) ∧
    scalarF (fun k => z.lookup k) openingState 49 batch = some (lam,s₆) ∧
    finalRoundsG (fun k => z.lookup k) s₆ cert start (d.shape.n-4) =
      some (current,last,List.ofFn rs) ∧
    roots.first = rootEntry v seedId input 0 roots.first.digest ∧
    roots.second = rootEntry v (idx 4) (semanticInput (st 4) 4 (records 4)) (st 4) (digest (body 4) 0) ∧
    roots.folded = rootEntry v foldId (absorbInput s₃ 33 round₁) s₃ (digest round₁ 0) ∧
    w = wireCoins d reg sample t g κ α β q ρ lam rs ∧
    a = wirePayload d input body claims ood boundary round₀ round₁ final batch cert

#print axioms Played
end StarkGen.FiatShamir.Discharge.Rust
