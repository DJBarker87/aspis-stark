import StarkGen.Zk.Uniform

/-! Deterministic challenge replay, conditional on a law for every
input to replay. The field-message view alone omits commitment roots. -/
noncomputable section
namespace StarkGen.Zk
open scoped Classical
set_option autoImplicit false

variable {S T X : Type}

/-- Actual tape mass at a single passing tape. Consistency means that,
for the same random coins, running the prover on that external tape
reproduces the tape under replay exactly when the interactive path took it. -/
theorem replayMass (coins : PMF S) (actual : S → T) (send : S → X)
    (replay : X → T) (t : T)
    (consistent : ∀ s, replay (send s) = t ↔ actual s = t) :
    coins.bind (fun s => PMF.pure (actual s)) t =
      (coins.bind (fun s => PMF.pure (send s))).bind (fun x => PMF.pure (replay x)) t := by
  simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
  apply tsum_congr
  intro s
  rw [show t = replay (send s) ↔ t = actual s from
    eq_comm.trans ((consistent s).trans eq_comm)]

/-- Equality of pass probabilities needs only the passing tapes, provided
the fixed-tape laws include *all* inputs to the common replay function. -/
theorem replayPass (coins : PMF S) (pass : Finset T) (replay : X → T)
    (left right : S → T) (sendL sendR : T → S → X)
    (pathL : ∀ t ∈ pass, ∀ s, replay (sendL t s) = t ↔ left s = t)
    (pathR : ∀ t ∈ pass, ∀ s, replay (sendR t s) = t ↔ right s = t)
    (joint : ∀ t ∈ pass, coins.bind (fun s => PMF.pure (sendL t s)) =
      coins.bind (fun s => PMF.pure (sendR t s))) :
    (∑ t ∈ pass, coins.bind (fun s => PMF.pure (left s)) t) =
    (∑ t ∈ pass, coins.bind (fun s => PMF.pure (right s)) t) := by
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [replayMass coins left _ replay t (pathL t ht),
      replayMass coins right _ replay t (pathR t ht), joint t ht]

#print axioms replayPass
end StarkGen.Zk
