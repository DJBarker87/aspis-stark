import StarkGen.FiatShamir.Discharge.Extract
import StarkGen.FiatShamir.Discharge.AcceptsIOP
import StarkGen.FiatShamir.Discharge.Decoded
import StarkGen.FiatShamir.Discharge.Closed

/-! A trace event for ordinary AIR-bound verification. The
bound uses the same predicate for a single proof and for adaptive calls. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

section
variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def submit (fmt : SeedFormat) :=
  decodedSubmit d reg (leafLayout d reg) (genGrouped (packing d reg)) (dec d reg fmt)

/-- Once the submission has been identified, the negative extraction
clause of genWin follows from the receipt, including on missing paths. -/
theorem win_of_receipt {u : User} {L : ℕ} {t : Trace} {l : Log Bytes X₀}
    {fmt : SeedFormat} (lift : GenLift d reg fmt fieldEnum u L t l)
    (ok : Clean (fun _ _ _ => False) l) (zk : ZkWeights c F G)
    (pub : List Bytes) (roots : GenRoots Bytes X₀) (leaves : GenLeaves I Bytes)
    (w : StarkGen.IOP.Coins c D₀ excluded) (a : Test → ℕ → Bytes)
    (g : List G) (hg : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (book : submit d reg fmt l (candidate d reg pub roots leaves w a))
    (paths : GenPaths D₀ excluded w (leafLayout d reg) roots leaves l)
    (decision : StarkGen.IOP.Accept c D₀
      (coefficientAir (logicalRows reg) (airOf d (publicValue d pub.flatten)
        (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ zk)) excluded
      (genFill (leafLayout d reg) (packet d reg a w) leaves) w)
    (miss : ¬ ∃ v, recover d reg fmt zk pub t
      ⟨roots.first.digest,roots.second.digest,roots.folded.digest,g,w .fold₀,w .fold₁,
        a .queries 0⟩ = some v ∧ StarkGen.IOP.Valid c (publicRelation d reg zk pub) v) :
    genWin d reg zk (leafLayout d reg) (lineScan d reg) (submit d reg fmt) l := by
  refine ⟨candidate d reg pub roots leaves w a,book,paths,decision,?_⟩
  rintro ⟨v,hv,valid⟩
  apply miss
  refine ⟨v,?_,valid⟩
  rw [← recover_eq d reg lift ok zk pub roots paths.first paths.second paths.folded
    (packet d reg a w) w g (a .queries 0) hg rfl]
  exact hv

theorem transfer (scope : Scope d) (id : Digest) (magic : Bytes) (u : User) {L : ℕ}
    (t : Trace) (l : Log Bytes X₀) (lift : GenLift d reg (.bound id) fieldEnum u L t l)
    (ok : Clean (fun _ _ _ => False) l) (fail : Failure d reg id magic t) :
    genWin d reg (verifierZk d) (leafLayout d reg) (lineScan d reg) (submit d reg (.bound id)) l := by
  obtain ⟨pub,proof,accept,miss⟩ := fail
  obtain ⟨roots,w,a,g,report,aff,played,paths,_,decision⟩ := accepts_iop d reg lift ok scope accept
  have book := decoded_positions d reg lift ok roots a w scope played
  unfold byteExtract at miss
  rw [report,Option.bind_some] at miss
  exact win_of_receipt d reg lift ok (verifierZk d) pub roots _ w a g aff book paths decision miss

theorem ordinary_bound (scope : Scope d) (id : Digest) (magic : Bytes)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d (.bound id) u L Q k) :
    prob (event fun y : Words L => Failure d reg id magic (byteRun u L [] y)) ≤
      genError d Q k L :=
  registered_non_interactive_decoded_verifier d reg scope (.bound id) fieldEnum
    (packing d reg) (leafLayout d reg) (lineScan d reg) (dec d reg (.bound id))
    u fits (Failure d reg id magic) (transfer d reg scope id magic u)
end

theorem fibonacci_bound (id : Digest) (magic : Bytes) (u : User) {L : ℕ}
    (fits : ScheduleFits fibD (.bound id) u L 0 1) :
    prob (event fun y : Words L => Failure fibD fibR id magic (byteRun u L [] y)) <
      1 / 2^133 :=
  fib_decoded (.bound id) fieldEnum (packing fibD fibR) (leafLayout fibD fibR)
    (lineScan fibD fibR) (dec fibD fibR (.bound id)) u fits _ (transfer fibD fibR fibS id magic u)

#print axioms win_of_receipt
#print axioms transfer
#print axioms ordinary_bound
#print axioms fibonacci_bound
end StarkGen.FiatShamir.Discharge.Rust
