import StarkGen.Transcript
import StarkGen.V2Transcript
import StarkGen.ProxProof

/-!
# The transcript bound with the proximity premise discharged

Composed model theorem. The three `Prox` premises of `transcript` are
supplied by `prox_of_johnson` (ArkLib's proof of BCH+25 Theorem 4.6, through
`StarkGen/ProxProof.lean`) from the Johnson conditions of `Config.WF`. What
remains are the atoms, the injective embeddings and the domain size.
-/

open Polynomial Finset
open scoped Classical
open V2.Sound

noncomputable section
namespace StarkGen

variable {E K I₂ : Type} [Field E] [Fintype E] [Field K] [Fintype K] [Fintype I₂]
  (cfg : Config) (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  (z : E → K) (x : Nodes K I₂) (p : Strategy (stage cfg m z x))

theorem transcript_closed (wf : cfg.WF) (len : Fintype.card I₂ = cfg.N₂)
    (ha : 1 / (Fintype.card E : ℚ) ≤ cfg.a) (hb : 1 / (Fintype.card K : ℚ) ≤ cfg.b)
    (hc : 1 / (Fintype.card (Outside m) : ℚ) ≤ cfg.c) (inj : Function.Injective z) :
    prob (failure cfg m z x p) ≤ ErrorBound cfg :=
  transcript cfg m z x p wf (prox_circle K wf) (prox_first K wf) (prox_second K wf) len
    ha hb hc inj

/-- At the V2 configuration: V2's `transcript` without the proximity premise. -/
theorem v2_transcript_closed (m : Finset E) [Nonempty (Outside m)] (z : E → K)
    (x : V2.Sound.Nodes K) (p : Strategy (V2.Sound.stage m z x))
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) (inj : Function.Injective z) :
    prob (V2.Sound.failure m z x p) ≤ R ∧ R < unit133 :=
  V2.transcript m z x p (v2_bch K) hf hg hm inj

#print axioms transcript_closed
#print axioms v2_transcript_closed

end StarkGen
