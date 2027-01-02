import StarkGen.Zk.Rounds
import StarkGen.Bytecode.Prefix

/-! Sumcheck on the prefix mask, with positive-degree coordinates. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Finset Bytecode
variable {F : Type} [Field F] {n k : ℕ}

abbrev Positive (F : Type) (n k : ℕ) := Fin n → Fin k → F
abbrev Coeff (F : Type) (n k : ℕ) := Masks F (Fin n) (Fin k)
abbrev Transcript (F : Type) (n k : ℕ) := Rounds F (Fin n) (Fin k)

def suffix (n : ℕ) (i : Fin n) : F := 2 ^ (n - (i.val + 1))

def sampleRounds (m : Coeff F n k) : Transcript F n k :=
  roundMap (2^(n-1)) (suffix n) m

def evaluate (x : Fin n → F) (m : Coeff F n k) :=
  ∑ i, (m.1 i + ∑ j, m.2 i j * x i ^ (j.val+1))

def changeAt (x : F) (p : Fin k → F) :=
  ∑ j, p j * (x ^ (j.val+1) - 1/2)

/-- After dividing the running claim by the remaining cube size,
each round adds one scaled evaluation. -/
def finish (x : Fin n → F) (r : Transcript F n k) :=
  r.1 / 2^n + ∑ i, changeAt (x i) (r.2 i) / suffix n i

theorem finish_add (x : Fin n → F) (r s : Transcript F n k) :
    finish x (r+s) = finish x r + finish x s := by
  simp only [finish,changeAt,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,
    sum_add_distrib,add_div]
  ring

theorem finish_mask (x : Fin n → F) (m : Coeff F n k)
    (two : (2:F) ≠ 0) (hn : 1 ≤ n) :
    finish x (sampleRounds m) = evaluate x m := by
  have hs (i : Fin n) : (suffix n i : F) ≠ 0 := pow_ne_zero _ two
  have aux (i : Fin n) :
      changeAt (x i) ((sampleRounds m).2 i) / suffix n i = changeAt (x i) (m.2 i) := by
    apply (div_eq_iff (hs i)).2
    rw [changeAt,changeAt,sum_mul]
    apply sum_congr rfl
    intro j _
    change suffix n i * m.2 i j * _ = _
    ring
  have first : (sampleRounds m).1 / 2^n =
      (∑ i, m.1 i) + (∑ i, ∑ j, m.2 i j)/2 := by
    change 2^(n-1) * (2 * (∑ i, m.1 i) + ∑ i, ∑ j, m.2 i j) / 2^n = _
    apply (div_eq_iff (pow_ne_zero _ two)).2
    rw [show (2:F)^n = 2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hn]]
    field_simp
  rw [finish,first,sum_congr rfl (fun i _ => aux i)]
  simp only [evaluate,changeAt,mul_sub,mul_one_div,sum_sub_distrib,sum_add_distrib,
    ← sum_div]
  ring

/-- The unmasked contributions are the positive coefficients of ηC.
The endpoints give the vanishing sum and public terminal evaluation. -/
structure Honest (x : Fin n → F) (v : Positive F n k) (endValue : F) (u : ℕ → F) : Prop where
  initial : u 0 = 0
  step : ∀ i : Fin n, u (i.val+1) = u i.val / 2 + changeAt (x i) (v i)
  last : u n = endValue

theorem finish_offset (x : Fin n → F) (v : Positive F n k) (z : F)
    (two : (2:F) ≠ 0) (u : ℕ → F) (h : Honest x v z u) :
    finish x (0,v) = z := by
  let g := fun j => u j / 2^(n-j)
  have term (i : Fin n) : changeAt (x i) (v i) / suffix n i = g (i.val+1) - g i.val := by
    unfold g suffix
    rw [h.step,show n-i.val = n-(i.val+1)+1 by omega,pow_succ]
    field_simp
    ring
  change 0 / (2:F)^n + ∑ i, changeAt (x i) (v i) / suffix n i = _
  rw [zero_div,zero_add,sum_congr rfl (fun i _ => term i),
    Fin.sum_univ_eq_sum_range (fun j => g (j+1) - g j),sum_range_sub]
  simp [g,h.initial,h.last]

theorem endClaim (x : Fin n → F) (v : Positive F n k) (z : F)
    (two : (2:F) ≠ 0) (hn : 1 ≤ n) (u : ℕ → F) (h : Honest x v z u)
    (m : Coeff F n k) :
    evaluate x m = finish x (sampleRounds m + (0,v)) - z := by
  rw [finish_add,finish_mask x m two hn,finish_offset x v z two u h,add_sub_cancel_right]

theorem packed_eval (d : Description) (x : Fin (cfgOf d).n → F)
    (m : Coeff F (cfgOf d).n (cfgOf d).dR) (col : IOP.Row (cfgOf d) → F)
    (hc : ∀ i, col (maskIndex d i 0) = m.1 i)
    (hp : ∀ i j, col (maskIndex d i j.succ) = m.2 i j) :
    (∑ r, col r * (prefixZk d (K := F)).weight x r) = evaluate x m := by
  rw [mask_contraction,evaluate]
  apply sum_congr rfl
  intro i _
  rw [maskPoly,Fin.sum_univ_succ]
  simp only [hc,hp,Fin.val_zero,pow_zero,mul_one,Fin.val_succ]

#print axioms endClaim
#print axioms packed_eval
end StarkGen.Zk.Prefix
