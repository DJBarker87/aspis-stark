import StarkGen.Bytecode.Model

/-! Author-declared positions after decoding. Both the row assignment and
the boundary are in logical order, after applying the digit permutation.
The description d carries the original programme and protocol with the
placement metadata removed. -/
open Polynomial Finset V2.Sound
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode

variable {E K : Type} [Field E] [Field K]

structure Placement (c : Config) where
  position : Fin c.n → Fin (c.dR + 1) → IOP.Row c
  boundary : IOP.Row c → Bool

variable {c : Config}

def declaredZk (a : Placement c) : ZkWeights c E K where
  weight x r := ∑ i, ∑ l : Fin (c.dR + 1),
    if a.position i l = r then x i ^ l.val else 0
  inactive r := if a.boundary r then 1 else 0

/-- No rank or injectivity assumption is needed for the slice degree. -/
theorem declared_degree (a : Placement c) :
    MaskDegree (declaredZk a (E := E) (K := K)) := by
  intro x k r
  let p := fun (i : Fin c.n) (l : Fin (c.dR + 1)) =>
    if a.position i l = r then
      (if i = k then X else C (x i)) ^ l.val else (0 : E[X])
  refine ⟨∑ i, ∑ l, p i l, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro l _
    have le : l.val ≤ c.dR := Nat.le_of_lt_succ l.isLt
    unfold p
    split_ifs <;> simp [le]
  · intro t
    simp only [declaredZk, eval_finsetSum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    by_cases h : i = k
    · subst i; simp [p, apply_ite (fun q : E[X] => q.eval t)]
    · simp [p, h, apply_ite (fun q : E[X] => q.eval t)]

open V2.Sound.Record (excluded excluded_size)
open scoped V2.Sound.Concrete
open StarkGen.Domain

section
variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)

local instance declaredSamples (a : Description) (h : Registered a) :
    Nonempty (Sample (configOf a).withM31 (Last (depthOf a h))) := sample_exists a h

/-- One ideal verifier tape, with the same extraction event as registered_concrete. -/
theorem registered_declared (scope : Scope d) (a : Placement (cfgOf d))
    (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan I) (P : IOP.Prover (cfgOf d) D₀ excluded) :
    prob (event fun r : IOP.Coins (cfgOf d) D₀ excluded =>
      IOP.Unexplained (cfgOf d) D₀ (airOf d pub bit ξ D₀ (declaredZk a)) excluded
        (IOP.run (cfgOf d) D₀ excluded P r) r scan (Equiv.refl _)
        (relOf d pub bit ξ D₀ (declaredZk a))) ≤ 1 / 2^128 := by
  obtain ⟨codes,len⟩ := description_codes d reg
  exact registered_model d reg scope pub bit ξ D₀ (declaredZk a) excluded scan P codes
    (declared_degree a) len card_f field_tower.2 excluded_size
end

#print axioms declared_degree
#print axioms registered_declared
end StarkGen.Bytecode
