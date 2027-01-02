import StarkGen.FiatShamir.Discharge.Positions
import StarkGen.FiatShamir.Discharge.VisibleAgree

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain
open V2.Sound.IOP.Sequential (causal)
open V2.Sound.RO.Exchange (Cell)
open V2.Sound.RO.Exchange.Strict.Sequential (readF foldRound quad)

variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample (cfgOf d) I) := sample_exists d reg
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
variable (roots : GenRoots Bytes (GenRaw (genSchedule d reg fieldEnum)))
  (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins (cfgOf d) (geometry (cfgOf d) (depthOf d reg)) excluded)
  {i j : Fin N} {x p : Bytes} {b state next : Digest} {n : ℕ}
variable (scope : Scope d)

include ok scope

theorem decoded_positions {pub : List Bytes} (play : Played d reg v pub roots w a) :
    ∃ pos, DecodedR d reg (leafLayout d reg) (genGrouped (packing d reg)) (dec d reg fmt)
      log (candidate d reg pub roots (genComplete (leafLayout d reg) roots) w a) pos := by
  obtain ⟨hp,all⟩ := played_positions d reg v ok roots a w scope play
  unfold Positioned at all
  choose pos atp coin sees using all
  refine ⟨pos,fun s => ⟨atp s,coin s,_,rfl,?_⟩⟩
  exact visible_agree d reg (sees s) fmt pub hp

#print axioms decoded_positions
end StarkGen.FiatShamir.Discharge.Rust
