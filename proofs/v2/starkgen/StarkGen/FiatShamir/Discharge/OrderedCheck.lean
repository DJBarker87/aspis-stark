import StarkGen.FiatShamir.Discharge.WireTape
import StarkGen.FiatShamir.Discharge.Residual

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
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
variable (scope : Scope d)
include ok scope

open StarkGen.IOP in
theorem ordered_check {i : Fin N} {payload : Bytes} {s last : Digest} {qs : List ℕ}
    (hm : openShape d 34 = some payload.length)
    (prod : Produced v i (absorbInput s 34 payload) (v.offers i))
    (run : queries (fun k => z.lookup k) s d 34 payload = some (qs,last))
    (w : Coins c D₀ excluded)
    (coin : chooseOrdered c d.protocol.queryDraws ((v.calls i).2 .queries (0 : Fin 1)) =
      some (w .queries))
    {T : Messages c I M F G} {A : Air c I F G} (decision : Accept c D₀ A excluded T w) :
    wireWeighted qs (w .residual) (onFibre d reg (left c D₀ excluded T w)) = 0 := by
  have loc := opening_located v ok scope (by decide) hm prod
  have grouped : genGrouped (packing d reg) .queries (v.calls i).2 = some (w .queries) := by
    rw [grouped_query]
    exact coin
  have he := ordered_residual d reg (fun k => z.lookup k) (v.calls i).2 (v.noise i)
    s (v.offers i) last payload qs (lookup_at v prod.1) (query_served v ok scope loc _ _ _)
    run w grouped T A
  exact he.1.trans decision.check

#print axioms ordered_check
end StarkGen.FiatShamir.Discharge.Rust
