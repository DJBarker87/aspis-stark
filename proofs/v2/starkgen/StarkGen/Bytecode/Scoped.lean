import StarkGen.Bytecode.Optional

open Polynomial Finset
open scoped Classical
open V2.Sound
noncomputable section
namespace StarkGen.Bytecode
open StarkGen.IOP
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
section
variable {d : Description}
    [Fintype E] [Fintype K] [Fintype I₂]
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (T : Messages (cfgOf d) I₂ B E K) (w : Coins (cfgOf d) D m)
    (p : Strategy (Game (cfgOf d) D m))


theorem tests_of (hf : Nat.card E = (2^31-1)^5) (hreg : Registered d) (scope : Scope d)
    (mask : MaskDegree zk) (protocol : ProtocolFields (cfgOf d) D (airOf d pub bit ξ D zk)
      m T w p (rowBits (dim hreg.1)).symm (layoutOf d bit)) :
    ScopedTests (cfgOf d) D (airOf d pub bit ξ D zk) m T w p
      (rowBits (dim hreg.1)).symm (layoutOf d bit) := by
  refine ⟨protocol.oracles, ⟨evaluation_of d pub bit ξ D zk, protocol.residuals, protocol.pair,
    protocol.partialSums⟩, protocol.opening, fun v _ hc => endpoint_of pub bit ξ D zk m w hf v hc,
    fun v hv hc => semantic_of pub bit ξ D zk m T w p hf hreg scope mask v
      (protocol.semantic v hv hc), ?_⟩
  by_cases hn : d.tables.length = 0
  · left
    have hv := hreg.1
    simp only [validOk, Bool.and_eq_true, beq_iff_eq] at hv
    change d.protocol.links = 0
    rw [hv.1.2,linksCount,List.length_eq_zero_iff.mp hn]
    rfl
  right
  obtain ⟨a,ha⟩ := ready_site hreg.1 hreg.2.1 scope.1 scope.2.1 hn
  have shape := shape_slots hreg.1 hreg.2.1 scope.1 ha
  refine ⟨slotsOf (cfgOf d) shape, char_of d hreg.2.1 hf, links_of d pub bit ξ D zk,
    protocol.tests (linkDegree_of hreg.1 bit), ?_⟩
  intro v _ _
  exact copy_equations pub bit ξ D zk (data _ D v) (trace _ D v) (w .copy) hf hreg scope hn
    (fun c h => funext (trace_eq _ D v c h)) shape

end

/-- Conditional model bound on one fresh verifier tape. No per-description
polynomial identities or degree promises are assumed. -/
theorem registered_sound_scope (d : Description) (hreg : Registered d) (scope : Scope d)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (p : Strategy (IOP.Game (cfgOf d) D m)) (scan : IOP.Scan I₂)
    (P : IOP.Prover (cfgOf d) D m)
    (C : IOP.Codes (cfgOf d) D) (mask : MaskDegree zk)
    (protocol : ∀ r, IOP.ProtocolFields (cfgOf d) D (airOf d pub bit ξ D zk) m
      (IOP.run (cfgOf d) D m P r) r p (rowBits (dim hreg.1)).symm (layoutOf d bit))
    (len : Fintype.card I₂ = (configOf d).N₂)
    (hf : Nat.card E = (2 ^ 31 - 1) ^ 5) (hg : Nat.card K = (2 ^ 31 - 1) ^ 10)
    (hm : m.card = 2 ^ 31 - 1) :
    prob (event fun r : IOP.Coins (cfgOf d) D m =>
      IOP.Unexplained (cfgOf d) D (airOf d pub bit ξ D zk) m (IOP.run (cfgOf d) D m P r) r scan
        (Equiv.refl _) (relOf d pub bit ξ D zk)) ≤ 1 / 2 ^ 128 :=
  by
    obtain ⟨wf,bound⟩ := Config.ok128_sound hreg.2.2
    exact (IOP.guarantee_scoped (cfgOf d) D (airOf d pub bit ξ D zk) m p scan (Equiv.refl _)
      (relOf d pub bit ξ D zk) P wf C (rowLayout d hreg.1 scope.1 pub bit ξ D zk)
      (fun r => tests_of pub bit ξ D zk m _ r p hf hreg scope mask (protocol r))
      (prox_circle K wf) (prox_first K wf) (prox_second K wf) len (field_atom hf)
      (extension_atom hg hf) (outside_atom m hm hf)).trans bound

#print axioms tests_of
#print axioms registered_sound_scope
end StarkGen.Bytecode
