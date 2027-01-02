import StarkGen.FiatShamir.Discharge.WireTape
import StarkGen.FiatShamir.Discharge.OpeningChecks
import StarkGen.FiatShamir.Discharge.ModeTable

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
include v ok

open StarkGen.IOP in
theorem wire_decision (pub : List Bytes) (suffix : Option Declared.Layout)
    (valid : ModeValid d suffix)
    (roots : GenRoots Bytes X₀) (h₀ : roots.first.absorbed log .copy)
    (h₁ : roots.second.absorbed log .theta) (h₂ : roots.folded.absorbed log .fold₁)
    (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (l : Layout) (hl : layout d = some l) (magic proof : Bytes)
    (scan : parseAndScan d magic l proof = some ()) (qs : List ℕ)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg) (index c D₀ excluded w j)))
    (merged : mergedMerkle d l proof qs (roots.first.digest,roots.second.digest)
      roots.folded.digest (fun k => z.lookup k) = some ())
    (geo : Rust.Geometry) (geom : checkedGeometry d qs (proof.drop l.geometry) = some geo)
    (g : List G) (hg : g.length = (cfgOf d).cols)
    (aff : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (values : List F) (vals : decodeFSlice (a .ood 0) ((d.shape.nOpen+1)*(cfgOf d).cols) = some values)
    (term : semEnd (a .masked) (w .masked) (packet d reg a w).total (cfgOf d).dR =
      terminal c D₀ (coefficientAir (logicalRows reg)
        (airOf d (publicValue d pub.flatten) (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀
          (weightsFor d reg suffix))) excluded w (packet d reg a w).answers)
    (diff : ∀ i j : Fin (cfgOf d).k, i ≠ j → points c D₀ excluded w i ≠ points c D₀ excluded w j)
    (cert : Bytes) (rows : ∀ i : Fin (cfgOf d).f, a .finalRounds i.val = slice cert (80*i.val) 80)
    (s last : Digest) (current : G) (rs : List F) (draws : rs = List.ofFn (w .finalRounds : Fin (cfgOf d).f → F)) :
    let x := slice proof l.openings (l.slot 0-l.openings)
    let out := wireFolds d reg l x qs geo g w
    let claim₁ := propagated d reg a w g values
    let zz := List.ofFn (parameter ∘ (w .ood : Fin (cfgOf d).k → Outside excluded))
    out.1 = out.2.1 →
    a .finalBatch 0 = encodeG claim₁ ++ encodeG out.2.2 →
    finalRoundsG (fun k => z.lookup k) s cert (claim₁ + out.2.2 * toG (w .finalBatch))
      (cfgOf d).f = some (current,last,rs) →
    finalMessageAtG (a .queries 0) (equalityTables rs).1 *
      (tableFor d suffix (pointWeights d zz) d (List.ofFn (w .masked : Fin (cfgOf d).n → F))
        (w .fold₀,w .fold₁) (w .kappa) rs (equalityTables rs).1 (equalityTables rs).2 +
      toG (queryWeightMlePairs geo rs (equalityTables rs).2
        (powersF (w .residual) (cfgOf d).q) * (show F from w .finalBatch))) = current →
    GenPaths D₀ excluded w (leafLayout d reg) roots (genComplete (leafLayout d reg) roots) log ∧
    StarkGen.IOP.Accept c D₀
      (coefficientAir (logicalRows reg) (airOf d (publicValue d pub.flatten)
        (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ (weightsFor d reg suffix))) excluded
      (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)) w := by
  intro x out claim₁ zz eq batch loop final
  have paths := paths_completed d reg v ok roots h₀ h₁ h₂ l proof qs w order
    (fun k _ j => canonical_leaves reg hl scan k j) merged
  obtain ⟨len,reads⟩ := fold_leaves d reg v ok roots h₀ h₁ h₂ l hl magic proof scan qs w order merged
  obtain ⟨res,start,input⟩ := opening_checks d reg l hl x len geom w g hg aff order a _
    reads values vals eq batch
  refine ⟨paths,(packet_accept_iff d reg a w _ _ start).mpr ⟨term,diff,res,?_⟩⟩
  exact (mode_certificate d reg suffix valid a w cert rows _ s last _ current rs input loop draws
    qs geo _ geom order (publicValue d pub.flatten) (publicBit pub.flatten)
    (AdjoinRoot.root quintic) (challenge_count reg).2).mpr final

#print axioms wire_decision
end StarkGen.FiatShamir.Discharge.Rust
