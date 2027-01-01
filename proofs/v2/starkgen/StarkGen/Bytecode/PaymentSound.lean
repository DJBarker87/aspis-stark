import StarkGen.Bytecode.HandPayment

open V2.Sound Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode.Payment
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

/-- Specialization to the decoded payment, on a fresh verifier tape.
Registration, the fixed strategy and the geometry are explicit premises. -/
theorem payment_bytecode_sound (hreg : Registered payment_description) (scope : Scope payment_description)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry cfg I₂ B E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample cfg I₂)]
    (p : Strategy (IOP.Game cfg D m)) (scan : IOP.Scan I₂)
    (P : IOP.Prover cfg D m)
    (C : IOP.Codes cfg D)
    (protocol : ∀ r, IOP.ProtocolFields cfg D (airOf payment_description pub bit ξ D paymentZk) m
      (IOP.run cfg D m P r) r p (rowBits (dim hreg.1)).symm (layoutOf payment_description bit))
    (len : Fintype.card I₂ = 524288)
    (hf : Nat.card E = (2 ^ 31 - 1) ^ 5) (hg : Nat.card K = (2 ^ 31 - 1) ^ 10)
    (hm : m.card = 2 ^ 31 - 1) :
    prob (event fun r : IOP.Coins cfg D m =>
      IOP.Unexplained cfg D (airOf payment_description pub bit ξ D paymentZk) m (IOP.run cfg D m P r) r scan
        (Equiv.refl _) (relOf payment_description pub bit ξ D paymentZk)) ≤ 1 / 2 ^ 128 :=
  registered_sound_scope payment_description hreg scope pub bit ξ D paymentZk m p scan P C
    mask_payment protocol len hf hg hm

#print axioms payment_bytecode_sound

theorem original_bound : ErrorBound v2 ≤ 7/10 * unit133 := by
  rw [v2_errorBound]
  exact submission_bound

theorem current_bound : ErrorBound cfg < 701/1000 * unit133 := by
  apply lt_of_le_of_lt _ errorBound_nk_lt_701
  rw [payment_config]
  apply sum_le_sum
  intro i _
  cases i
  case affineBatch =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by decide))
      (Nat.cast_nonneg _)) le_rfl
  case fold₀ =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    exact add_le_add (Nat.cast_le.mpr (by decide)) le_rfl
  case fold₁ =>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg atom)
    exact add_le_add (Nat.cast_le.mpr (by decide)) le_rfl
  all_goals exact le_rfl

/-- The split-key hand equations on logical rows and producer-indexed links.
`hand_bridge` gives the coefficient- and tag-ordered presentation. -/
theorem payment_sound (reg : Registered pay) (scope : Scope pay)
    [Fintype E] [Fintype K] (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) [Fintype I₂]
    (D : IOP.Geometry cfg I₂ B E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample cfg I₂)]
    (scan : IOP.Scan I₂) (P : IOP.Prover cfg D m)
    (C : IOP.Codes cfg D) (len : Fintype.card I₂ = 524288)
    (hf : Nat.card E = (2^31-1)^5) (hg : Nat.card K = (2^31-1)^10)
    (hm : m.card = 2^31-1) :
    prob (event fun r : IOP.Coins cfg D m =>
      IOP.Unexplained cfg D (handLogical pub bit ξ D paymentZk) m (IOP.run cfg D m P r) r scan
        (Equiv.refl _) (handRelation pub bit ξ D paymentZk)) < 701/1000 * unit133 := by
  have h := registered_error pay reg scope pub bit ξ D paymentZk m scan P C mask_payment
    len hf hg hm
  have hr : relOf pay pub bit ξ D paymentZk = handRelation pub bit ξ D paymentZk := by
    unfold relOf handRelation
    rw [hand_logical pub bit ξ D paymentZk hf reg scope]
  rw [hr,hand_logical pub bit ξ D paymentZk hf reg scope] at h
  exact h.trans_lt current_bound

open V2.Sound.Record (excluded excluded_size)
open scoped V2.Sound.Concrete
open StarkGen.Domain

section
variable (reg : Registered pay)
local notation "D₀" => geometry cfg (depthOf pay reg)
local instance samples (h : Registered pay) :
    Nonempty (Sample (configOf pay).withM31 (Last (depthOf pay h))) := sample_exists pay h

theorem payment_concrete (scope : Scope pay) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan (Last (depthOf pay reg))) (P : IOP.Prover cfg D₀ excluded) :
    prob (event fun r : IOP.Coins cfg D₀ excluded =>
      IOP.Unexplained cfg D₀ (handLogical pub bit ξ D₀ paymentZk) excluded
        (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _)
        (handRelation pub bit ξ D₀ paymentZk)) < 701/1000 * unit133 := by
  obtain ⟨codes,len⟩ := description_codes pay reg
  exact payment_sound reg scope pub bit ξ D₀ excluded scan P codes len card_f
    field_tower.2 excluded_size
end

#print axioms payment_concrete
#print axioms original_bound
#print axioms current_bound
#print axioms payment_sound
end StarkGen.Bytecode.Payment
