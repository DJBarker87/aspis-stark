import StarkGen.Bytecode.StrategyAdapter
import StarkGen.Bytecode.Prefix
import StarkGen.RegisteredDomain

open V2.Sound
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
open IOP
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

theorem no_links {d : Description} (hv : validOk d = true) (hn : d.tables.length = 0) :
    (cfgOf d).links = 0 := by
  simp only [validOk,Bool.and_eq_true,beq_iff_eq] at hv
  change d.protocol.links = 0
  rw [hv.1.2,linksCount,List.length_eq_zero_iff.mp hn]
  rfl

/-- A fixed strategy constructed from the prover. The copy test uses no
slots when there is no table. -/
theorem registered_error (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (scan : Scan I₂) (P : Prover (cfgOf d) D m)
    (C : Codes (cfgOf d) D) (mask : MaskDegree zk)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins (cfgOf d) D m =>
      Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ ErrorBound (cfgOf d) := by
  let c := cfgOf d
  let A := airOf d pub bit ξ D zk
  let bits := (rowBits (dim hreg.1)).symm
  let L : BaseTrace c E → Links c E := layoutOf d bit
  obtain ⟨wf,_⟩ := Config.ok128_sound hreg.2.2
  let j := firstDirection wf
  let p := strategyOf c D A m bits L j P
  have laws : SumcheckLaws c D A bits := by
    refine ⟨evaluation_of d pub bit ξ D zk, finalEval_of pub bit ξ D zk,
      oodWeight_of pub bit ξ D zk, ?_⟩
    intro t z θ y μ η
    exact ⟨summand pub bit ξ t z θ y μ η zk,
      terminal_value pub bit ξ t z θ y μ η D zk hreg.2.1,
      boolean_total pub bit ξ t z θ y μ η D zk hreg.1 hreg.2.1 scope.1 scope.2.1,
      summand_degree pub bit ξ t z θ y μ η zk hreg.1 scope.2.2.2.1 mask⟩
  refine (guarantee_scoped c D A m p scan (Equiv.refl _) (relOf d pub bit ξ D zk)
    P wf (bits := bits) (layout := L) C (rowLayout d hreg.1 scope.1 pub bit ξ D zk)
    (fun r => ?_) (prox_circle K wf) (prox_first K wf) (prox_second K wf) len
    (field_atom hf) (extension_atom hg hf) (outside_atom m hm hf))
  refine ⟨strategy_oracles c D A m bits L j P r, strategy_final c D A m bits L j P r wf laws,
    strategy_opening c D A m bits L j P r wf C len,
    fun _ _ => endpoint_of_weight c D A m r hf laws.oodWeight,
    fun v hv _ => strategy_semantic c D A m bits L j P r wf C len laws v hv, ?_⟩
  by_cases hn : d.tables.length = 0
  · exact Or.inl (no_links hreg.1 hn)
  obtain ⟨slots, full⟩ := airLaws_of pub bit ξ D zk hf hreg scope mask hn
  exact Or.inr ⟨slots, strategy_copy c D A m bits L slots j P r wf C len full⟩

theorem registered_model (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (scan : Scan I₂) (P : Prover (cfgOf d) D m)
    (C : Codes (cfgOf d) D) (mask : MaskDegree zk)
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : Coins (cfgOf d) D m =>
      Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2^128 :=
  (registered_error d hreg scope pub bit ξ D zk m scan P C mask len hf hg hm).trans
    (Config.ok128_sound hreg.2.2).2

open V2.Sound.Record (excluded excluded_size)
open scoped V2.Sound.Concrete
open StarkGen.Domain

section
variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)

local instance samples (a : Description) (h : Registered a) :
    Nonempty (Sample (configOf a).withM31 (Last (depthOf a h))) := sample_exists a h

/-- The concrete fields, domain and mask of the registered verifier model. -/
theorem registered_concrete (scope : Scope d) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan I) (P : IOP.Prover (cfgOf d) D₀ excluded) :
    prob (event fun r : IOP.Coins (cfgOf d) D₀ excluded =>
      IOP.Unexplained (cfgOf d) D₀ (airOf d pub bit ξ D₀ (verifierZk d)) excluded
        (IOP.run (cfgOf d) D₀ excluded P r) r scan (Equiv.refl _)
        (relOf d pub bit ξ D₀ (verifierZk d))) ≤ 1 / 2^128 := by
  obtain ⟨codes,len⟩ := description_codes d reg
  exact registered_model d reg scope pub bit ξ D₀ (verifierZk d) excluded scan P codes
    verifier_degree len card_f field_tower.2 excluded_size
end

#print axioms no_links
#print axioms registered_error
#print axioms registered_model
#print axioms registered_concrete
end StarkGen.Bytecode
