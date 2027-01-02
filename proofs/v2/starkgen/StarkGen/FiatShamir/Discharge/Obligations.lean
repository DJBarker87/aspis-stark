import StarkGen.FiatShamir.Discharge.Parameters

/-!
# The restoration and transfer hypotheses

`registered_non_interactive` has two hypotheses that concern the verifier
rather than the model: `restore : GenRestoration …` and `transfer`. Both are
deterministic statements about individual logs and traces.

`restore_empty` shows that `GenRestoration` holds for the empty submission
rule, for every description, layout, sampler and book. With that rule
`genWin` is false on every log (`win_empty`), and `transfer_empty_iff` shows
that `transfer` then says exactly that the event `E` fails on every trace
that has a collision-free lift. So the restoration hypothesis can always be
met; the content of the theorem for a given event lies in proving
`transfer` for a submission rule whose restoration is also proved.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain StarkGen.FiatShamir
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge

section Registered

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)

local instance instSampleObl : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

theorem restore_empty {P X : Type} (zk : ZkWeights c F G) (layout : GenLayout c I M F G P)
    (sample : Sampler (Game c D₀ excluded) X) (book : Book (Game c D₀ excluded) P X) :
    GenRestoration d hreg zk layout (fun _ _ => False) sample book :=
  ⟨fun _ _ h => h.elim⟩

theorem win_empty {P X : Type} (zk : ZkWeights c F G) (layout : GenLayout c I M F G P)
    (scan : IOP.Scan I) (l : Log P X) :
    ¬ genWin d hreg zk layout scan (fun _ _ => False) l :=
  fun ⟨_, h, _⟩ => h

theorem transfer_empty_iff (fmt : SeedFormat) (e : Fin orderF ≃ F) (zk : ZkWeights c F G)
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I) (u : User) (L : ℕ)
    (E : Trace → Prop) :
    (∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l → E t →
      genWin d hreg zk layout scan (fun _ _ => False) l) ↔
    (∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l → ¬ E t) :=
  ⟨fun h t l v ok hE => win_empty d hreg zk layout scan l (h t l v ok hE),
   fun h t l v ok hE => (h t l v ok hE).elim⟩

end Registered

#print axioms restore_empty
#print axioms win_empty
#print axioms transfer_empty_iff

end StarkGen.FiatShamir.Discharge
