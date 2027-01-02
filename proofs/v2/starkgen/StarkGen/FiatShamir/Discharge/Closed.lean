import StarkGen.FiatShamir.Discharge.Restore
import StarkGen.FiatShamir.Discharge.Instances

/-!
# The non-interactive theorem with restoration discharged

`registered_non_interactive` (Soundness.lean) takes a submission rule with two
hypotheses, `restore` and `transfer`. For a decoded rule
(`decodedSubmit … dec`, Restore.lean) with its book `bookDec … dec`,
`decoded_restoration` proves `restore` for every decoder `dec`, so the theorems
below keep only `transfer`: an accepted byte trace `E t` on a clean lifted log
gives a submission of the decoded rule that passes the Merkle checks and the
IOP decision and has no valid extracted witness.

The declared-mask variant needs no `Declared.Accepted` hypothesis:
`declared_degree a` gives `MaskDegree (declaredZk a)` for every placement.

Statement class: model theorem (random-oracle model), conditional on `transfer`.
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

local instance instSampleClosed : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

/-- The decoders of the byte model: a slot, the log before its challenge and the
challenge key give a representative submission. -/
abbrev Decoder (e : Fin orderF ≃ F) :=
  Slot (cfgOf d).n (cfgOf d).f → Log Bytes (GenRaw (genSchedule d hreg e)) → Key Bytes →
    Option (GenSubmission d hreg Bytes (GenRaw (genSchedule d hreg e)))

theorem registered_non_interactive_decoded (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) (zk : ZkWeights c F G) (mask : MaskDegree zk)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I) (dec : Decoder d hreg e)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg zk layout scan
        (decodedSubmit d hreg layout (genGrouped decode) dec) l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L :=
  registered_non_interactive d hreg scope fmt e zk mask decode
    (bookDec d hreg zk layout dec) layout scan _
    (decoded_restoration d hreg zk layout (genGrouped decode) dec) u fits E transfer

theorem registered_non_interactive_decoded_verifier (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I) (dec : Decoder d hreg e)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg (verifierZk d) layout scan
        (decodedSubmit d hreg layout (genGrouped decode) dec) l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L :=
  registered_non_interactive_decoded d hreg scope fmt e (verifierZk d) verifier_degree
    decode layout scan dec u fits E transfer

theorem registered_non_interactive_decoded_declared (scope : Scope d) (fmt : SeedFormat)
    (e : Fin orderF ≃ F) (a : Placement c)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (layout : GenLayout c I M F G Bytes) (scan : IOP.Scan I) (dec : Decoder d hreg e)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift d hreg fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin d hreg (declaredZk a) layout scan
        (decodedSubmit d hreg layout (genGrouped decode) dec) l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) ≤ genError d Q k L :=
  registered_non_interactive_decoded d hreg scope fmt e (declaredZk a) (declared_degree a)
    decode layout scan dec u fits E transfer

end Registered

/-! ## Instances: one submission, no other reads -/

local instance instSampleClosedAny (a : Description) (h : Registered a) :
    Nonempty (StarkGen.Sample (cfgOf a) (Last (depthOf a h))) := sample_exists a h

theorem fib_decoded (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule fibD fibR e)
      (IOP.Game (cfgOf fibD) (geometry (cfgOf fibD) (depthOf fibD fibR)) excluded))
    (layout : GenLayout (cfgOf fibD) (Last (depthOf fibD fibR)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf fibD fibR))) (dec : Decoder fibD fibR e)
    (u : User) {L : ℕ} (fits : ScheduleFits fibD fmt u L 0 1) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift fibD fibR fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin fibD fibR (verifierZk fibD) layout scan
        (decodedSubmit fibD fibR layout (genGrouped decode) dec) l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) < 1 / 2^133 :=
  fib_single fmt e decode (bookDec fibD fibR (verifierZk fibD) layout dec) layout scan _
    (decoded_restoration fibD fibR (verifierZk fibD) layout (genGrouped decode) dec)
    u fits E transfer

theorem pay2_decoded (fmt : SeedFormat) (e : Fin orderF ≃ F) (a : Placement (cfgOf payD))
    (decode : GenPacking (genSchedule payD payR e)
      (IOP.Game (cfgOf payD) (geometry (cfgOf payD) (depthOf payD payR)) excluded))
    (layout : GenLayout (cfgOf payD) (Last (depthOf payD payR)) M F G Bytes)
    (scan : IOP.Scan (Last (depthOf payD payR))) (dec : Decoder payD payR e)
    (u : User) {L : ℕ} (fits : ScheduleFits payD fmt u L 0 1) (E : Trace → Prop)
    (transfer : ∀ t l, GenLift payD payR fmt e u L t l → Clean (fun _ _ _ => False) l →
      E t → genWin payD payR (declaredZk a) layout scan
        (decodedSubmit payD payR layout (genGrouped decode) dec) l) :
    prob (event fun y : Words L => E (byteRun u L [] y)) < 1 / 2^133 :=
  pay2_single fmt e a decode (bookDec payD payR (declaredZk a) layout dec) layout scan _
    (decoded_restoration payD payR (declaredZk a) layout (genGrouped decode) dec)
    u fits E transfer

#print axioms registered_non_interactive_decoded
#print axioms registered_non_interactive_decoded_verifier
#print axioms registered_non_interactive_decoded_declared
#print axioms fib_decoded
#print axioms pay2_decoded

end StarkGen.FiatShamir.Discharge
