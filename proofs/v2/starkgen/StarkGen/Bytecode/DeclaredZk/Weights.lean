import StarkGen.Bytecode.DeclaredPayment
import StarkGen.Bytecode.PaymentMask

/-! The compact payment declaration, records (4,2,8) and (60,2,2) with
twelve boundary words, gives exactly the kind-4 weights `paymentZk`.
Write k = 16b + s for a coefficient. Under tau = [3,4,2,0,1] its logical
row is 16(b mod 4 + 4s) + ⌊b/4⌋. -/
noncomputable section
namespace StarkGen.Bytecode.DeclaredZk
open Payment Declared Finset
open scoped Classical
set_option maxRecDepth 8192

variable {E K : Type} [Field E] [Field K]

local notation "cfg" => cfgOf payment_description

/-- The logical row of coefficient k. -/
def lrow (k : ℕ) : ℕ := 16 * ((k / 16) % 4 + 4 * (k % 16)) + k / 64

theorem logical_eq (k : ℕ) (hk : k < 1024) : logicalIndex paymentV2 k = lrow k := by
  have h0 : ([3,4,2,0,1] : List ℕ).getD 0 0 = 3 := rfl
  have h1 : ([3,4,2,0,1] : List ℕ).getD 1 0 = 4 := rfl
  have h2 : ([3,4,2,0,1] : List ℕ).getD 2 0 = 2 := rfl
  have h3 : ([3,4,2,0,1] : List ℕ).getD 3 0 = 0 := rfl
  have h4 : ([3,4,2,0,1] : List ℕ).getD 4 0 = 1 := rfl
  change ∑ a ∈ range 5, (k / 4^a % 4) * 4^(([3,4,2,0,1] : List ℕ).getD a 0) = lrow k
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4]
  norm_num [lrow]
  omega

/-- Base-four digits p, q, u, v, w of a coefficient, lowest first. -/
theorem lrow_digits (p q u v w : ℕ) (hp : p < 4) (hq : q < 4) (hu : u < 4) (hv : v < 4)
    (hw : w < 4) : lrow (p + 4*q + 16*u + 64*v + 256*w) = v + 4*w + 16*u + 64*p + 256*q := by
  unfold lrow
  omega

/-- Every coefficient below 1024 has five base-four digits. -/
theorem digits {k : ℕ} (hk : k < 1024) : ∃ p q u v w, p < 4 ∧ q < 4 ∧ u < 4 ∧ v < 4 ∧ w < 4 ∧
    k = p + 4*q + 16*u + 64*v + 256*w :=
  ⟨k%4, k/4%4, k/16%4, k/64%4, k/256, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Distinct coefficients have distinct logical rows. -/
theorem lrow_inj {k k' : ℕ} (hk : k < 1024) (hk' : k' < 1024) (h : lrow k = lrow k') :
    k = k' := by
  obtain ⟨p, q, u, v, w, hp, hq, hu, hv, hw, rfl⟩ := digits hk
  obtain ⟨p', q', u', v', w', hp', hq', hu', hv', hw', rfl⟩ := digits hk'
  rw [lrow_digits _ _ _ _ _ hp hq hu hv hw, lrow_digits _ _ _ _ _ hp' hq' hu' hv' hw'] at h
  omega

/-- 64 cases of the tail split. -/
theorem split_val : ∀ t : Fin 64,
    (split t).1.1.val = t.val / 16 ∧ (split t).1.2.val = t.val / 4 % 4 ∧
      (split t).2.val = t.val % 4 := by
  decide

theorem split_symm_val : ∀ x y z : Fin 4,
    (split.symm ((x, y), z)).val = z.val + 4 * (y.val + 4 * x.val) := by
  decide

/-- tau sends a logical row to the row numbered by its coefficient. -/
theorem tau_row (r : IOP.Row cfg) : lrow (rowIdx (tau r)) = rowIdx r := by
  obtain ⟨⟨t, a⟩, b⟩ := r
  obtain ⟨s1, s2, s3⟩ := split_val t
  have e := split_symm_val a b (split t).2
  change lrow (((split.symm ((a, b), (split t).2)).val * 4 + (split t).1.1.val) * 4
    + (split t).1.2.val) = (t.val * 4 + a.val) * 4 + b.val
  rw [e, s1, s2, s3]
  have ht : t.val < 64 := t.isLt
  have := a.isLt; have := b.isLt
  have re : ((t.val % 4 + 4 * (b.val + 4 * a.val)) * 4 + t.val / 16) * 4 + t.val / 4 % 4 =
      t.val / 4 % 4 + 4 * (t.val / 16) + 16 * (t.val % 4) + 64 * b.val + 256 * a.val := by
    ring
  rw [re, lrow_digits _ _ _ _ _ (Nat.mod_lt _ (by norm_num)) (by omega) (Nat.mod_lt _ (by norm_num))
    b.isLt a.isLt]
  omega

/-- The declared position of coefficient k is the row r exactly when
k is the coefficient that paymentZk reads at r. -/
theorem position_iff {k : ℕ} (hk : k < 1024) (r : IOP.Row cfg) :
    (rowOf (logicalIndex paymentV2 k) : IOP.Row cfg) = r ↔ k = rowIdx (tau r) := by
  have four : 4 ≤ (cfg).n := by change 4 ≤ 10; omega
  have small (m : ℕ) (hm : m < 1024) : lrow m < 2 ^ (cfg).n := by
    change lrow m < 2^10; unfold lrow; omega
  have tlt : rowIdx (tau r) < 1024 := row_lt four (tau r)
  constructor
  · intro h
    have e := index_inverse (c := cfg) four (small k hk)
    rw [← logical_eq k hk, h] at e
    exact lrow_inj hk tlt (by rw [tau_row, e, logical_eq k hk])
  · rintro rfl
    rw [logical_eq _ tlt, tau_row, row_inverse]

/-- Coefficient of power l in round i under the two records. -/
def pos (i : Fin 10) (l : Fin 28) : ℕ :=
  index compact.positions 28 i.val l.val

theorem pos_eq (i : Fin 10) (l : Fin 28) :
    pos i l = 16 * ((if i.val < 8 then 4 + 2 * i.val else 44 + 2 * i.val) + l.val / 14)
      + l.val % 14 := by
  have hb : ([4,6,8,10,12,14,16,18,60,62] : List ℕ).getD i.val 0 =
      if i.val < 8 then 4 + 2 * i.val else 44 + 2 * i.val := by
    fin_cases i <;> rfl
  change 16 * ((blocksOf [⟨4,2,8⟩,⟨60,2,2⟩]).getD i.val 0 + l.val / 14) + l.val % 14 = _
  rw [compact_blocks, hb]

theorem pos_lt (i : Fin 10) (l : Fin 28) : pos i l < 1024 := by
  rw [pos_eq]; have := i.isLt; have := l.isLt; split_ifs <;> omega

/-- Coefficient j is declared for (i, l) exactly when the kind-4 slot
reads x i ^ l at j. -/
theorem hit (i : Fin 10) (l : Fin 28) (j : ℕ) :
    pos i l = j ↔ (j % 16 < 14 ∧ maskCoord j = some i ∧ maskPower j = l.val) := by
  have hi := i.isLt; have hl := l.isLt
  rw [pos_eq]
  constructor
  · intro h
    subst h
    refine ⟨by split_ifs <;> omega, ?_, by unfold maskPower; split_ifs <;> omega⟩
    unfold maskCoord
    split_ifs <;> first
      | (simp only [Option.some.injEq, Fin.ext_iff, Fin.val_mk]; omega)
      | (exfalso; omega)
  · rintro ⟨hs, hc, hp⟩
    unfold maskPower at hp
    unfold maskCoord at hc
    split_ifs at hc with ha hb <;> first
      | (simp only [Option.some.injEq, Fin.ext_iff] at hc; split_ifs <;> omega)
      | simp at hc

theorem power_lt {j : ℕ} (hs : j % 16 < 14) : maskPower j < 28 := by unfold maskPower; omega

/-- Mask weights agree at every point and row. -/
theorem compact_weight (reg : Registered paymentV2) (x : Fin 10 → E) (r : IOP.Row cfg) :
    (declaredZk (K := K) (placement reg compact)).weight x r =
      (paymentZk (K := K)).weight x r := by
  change (∑ i : Fin 10, ∑ l : Fin 28,
      if (rowOf (logicalIndex paymentV2 (pos i l)) : IOP.Row cfg) = r then x i ^ l.val else 0) =
    maskSlot x (rowIdx (tau r))
  simp_rw [position_iff (pos_lt _ _) r, hit]
  generalize rowIdx (tau r) = j
  unfold maskSlot
  by_cases hs : j % 16 < 14
  · rw [if_pos hs]
    cases hc : maskCoord j with
    | none => simp
    | some i₀ =>
      simp only [hs, true_and, Option.some.injEq]
      rw [Fintype.sum_eq_single i₀ (fun i hi => by
        refine Finset.sum_eq_zero fun l _ => if_neg fun h => hi h.1.symm)]
      rw [Fintype.sum_eq_single ⟨maskPower j, power_lt hs⟩ (fun l hl => by
        refine if_neg fun h => hl (Fin.ext h.2.symm))]
      simp
  · rw [if_neg hs]
    simp [hs]

/-- The boundary dictionary is the complement of the payment's active
rows. One check per coefficient on 16-bit words; no field arithmetic. -/
theorem bitmap : ∀ k < 1024,
    boundaryBit compact k = !decide (lrow k ∈ (sets.getD 0 default).rows) := by
  decide +kernel

/-- Boundary weights agree at every row. -/
theorem compact_inactive (reg : Registered paymentV2) (r : IOP.Row cfg) :
    (declaredZk (E := E) (placement reg compact)).inactive r =
      (paymentZk (E := E) (K := K)).inactive r := by
  let k := (perm reg).symm r
  have hk : (rowOf (logicalIndex paymentV2 k.val) : IOP.Row cfg) = r :=
    (perm reg).apply_symm_apply r
  have e : k.val = rowIdx (tau r) := (position_iff k.isLt r).mp hk
  change (if boundaryBit compact k.val then 1 else 0) =
    (if rowIdx r ∈ (sets.getD 0 default).rows then 0 else 1)
  rw [bitmap _ k.isLt, e, tau_row]
  by_cases hm : rowIdx r ∈ (sets.getD 0 default).rows <;> simp [hm]

theorem zk_ext {c : Config} {a b : ZkWeights c E K} (h₁ : a.weight = b.weight)
    (h₂ : a.inactive = b.inactive) : a = b := by
  cases a; cases b; cases h₁; cases h₂; rfl

/-- The general model's weights for the compact declaration are paymentZk. -/
theorem compact_zk (reg : Registered paymentV2) :
    declaredZk (E := E) (K := K) (placement reg compact) = paymentZk :=
  zk_ext (funext fun x => funext fun r => compact_weight reg x r)
    (funext fun r => compact_inactive reg r)

section
variable {B I₂ : Type} [Field B] (reg : Registered paymentV2)
  (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)

/-- Every field of the AIR denoted by paymentV2, including the terminal,
mask total and weights, is the same under both weight tables. -/
theorem compact_air :
    airOf paymentV2 pub bit ξ D (declaredZk (placement reg compact)) =
      airOf paymentV2 pub bit ξ D paymentZk := by
  rw [compact_zk]

theorem compact_relation :
    relOf paymentV2 pub bit ξ D (declaredZk (placement reg compact)) =
      relOf paymentV2 pub bit ξ D paymentZk := by
  rw [compact_zk]
end

open V2.Sound
open V2.Sound.Record (excluded)
open scoped V2.Sound.Concrete
open StarkGen.Domain

local notation "I" => Last (depthOf paymentV2 registered_v2)
local notation "D₀" => geometry cfg (depthOf paymentV2 registered_v2)
local instance : Nonempty (Sample cfg I) :=
  sample_exists paymentV2 registered_v2

/-- `accepted_bound` for the compact declaration, restated with paymentZk. -/
theorem compact_payment_bound (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (scan : IOP.Scan I) (P : IOP.Prover cfg D₀ excluded) :
    prob (event fun r : IOP.Coins cfg D₀ excluded =>
      IOP.Unexplained cfg D₀ (airOf paymentV2 pub bit ξ D₀ paymentZk) excluded
        (IOP.run cfg D₀ excluded P r) r scan (Equiv.refl _)
        (relOf paymentV2 pub bit ξ D₀ paymentZk)) ≤ 1 / 2^128 := by
  have h := accepted_bound compact_registered pub bit ξ scan P
  rwa [compact_zk] at h

#print axioms logical_eq
#print axioms tau_row
#print axioms position_iff
#print axioms hit
#print axioms bitmap
#print axioms compact_weight
#print axioms compact_inactive
#print axioms compact_zk
#print axioms compact_air
#print axioms compact_relation
#print axioms compact_payment_bound
end StarkGen.Bytecode.DeclaredZk
