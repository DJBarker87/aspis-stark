import StarkGen.FiatShamir.Discharge.RoundValue

/-! The wire batches a complete column before combining columns.
The model combines columns in each claim and then evaluates in κ. -/
open V2.Sound V2.Sound.RO Polynomial Finset
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readF)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem sum_range_list {K : Type} [AddCommMonoid K] (n : ℕ) (f : ℕ → K) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

def column (d : Description) (g : List G) (values : List F) (ood : Bytes)
    (kappa : F) (j : ℕ) :=
  let ends := (List.range d.protocol.oodPoints).map fun k => readF ood (k*g.length+j)
  let opens := (List.range (d.shape.nOpen+1)).map fun k => values.getD (k*g.length+j) 0
  (opens ++ ends).foldr (fun c a => c + kappa*a) 0

theorem ranges {K : Type} (n k : ℕ) (a b : ℕ → K) :
    (List.range n).map a ++ (List.range k).map b =
      List.ofFn (fun i : Fin (n+k) => if i.val < n then a i.val else b (i.val-n)) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    rw [List.getElem_ofFn]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hi]

variable (d : Description)
local notation "c" => cfgOf d

theorem column_value (zk : d.protocol.zk = true)
    (a : Test → ℕ → Bytes) (g : List G) (hg : g.length = (cfgOf d).cols)
    (values : List F) (vals : decodeFSlice (a .ood 0)
      ((d.shape.nOpen+1)*(cfgOf d).cols) = some values) (kappa : F)
    (j : Fin (cfgOf d).cols) :
    column d g values (a .affineBatch 0) kappa j.val =
      ∑ i : Fin (cfgOf d).claims, answersOf d a i j * kappa^i.val := by
  have eq : (cfgOf d).openings = d.shape.nOpen+1 := by
    change d.shape.nOpen + (if d.protocol.zk then 1 else 0) = _
    rw [ite_eq_left zk]
  have point (i : ℕ) (hi : i < (cfgOf d).openings) :
      values.getD (i*(cfgOf d).cols+j.val) 0 = readF (a .ood 0) (i*(cfgOf d).cols+j.val) := by
    have lt := Nat.mul_le_mul_right (cfgOf d).cols hi
    rw [eq, Nat.succ_mul] at lt
    have h : i*(cfgOf d).cols+j.val < (d.shape.nOpen+1)*(cfgOf d).cols := by omega
    rw [decoded_coefficients _ _ _ vals]
    simp [List.getD,h]
  have he : (List.range (d.shape.nOpen+1)).map (fun k => values.getD (k*g.length+j.val) 0) ++
      (List.range d.protocol.oodPoints).map (fun k => readF (a .affineBatch 0) (k*g.length+j.val)) =
      List.ofFn (fun i => answersOf d a i j) := by
    rw [hg,← eq, ranges]
    apply congrArg List.ofFn
    funext i
    unfold answersOf
    split
    · exact point _ (by assumption)
    · rfl
  unfold column
  dsimp only
  rw [he, ← horner,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial]

open StarkGen.IOP in
theorem affine_commute (cfg : StarkGen.Config) (gamma : Fin (cfg.cols-1) → G)
    (vals : Answers cfg F) (k : F) (v : G) :
    (combined cfg (fun i => batch cfg gamma (fun j => toG (vals i j))) v).eval (toG k) =
      v + toG k * batch cfg gamma
        (fun j => toG (∑ i, vals i j * k^i.val)) := by
  rw [combined,ofFn_eq_sum_monomial,eval_finsetSum,Fin.sum_univ_succ]
  simp only [eval_monomial,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,
    Fin.val_succ,pow_succ]
  simp only [batch,smul_eq_mul,map_sum,map_mul,map_pow,sum_mul,mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

open StarkGen.IOP in
theorem wire_claim (reg : Registered d) (zk : d.protocol.zk = true)
    (a : Test → ℕ → Bytes) (g : List G) (hg : g.length = (cfgOf d).cols)
    (values : List F) (vals : decodeFSlice (a .ood 0)
      ((d.shape.nOpen+1)*(cfgOf d).cols) = some values) (k : F) (v : G) :
    batchClaim d g values (a .affineBatch 0) v k =
      (combined c (fun i => batch c (fun j => g.getD (j.val+1) 0)
        (fun j => toG (answersOf d a i j))) v).eval (toG k) := by
  have pos : 0 < (cfgOf d).cols :=
    lt_of_le_of_lt (Nat.zero_le _) (StarkGen.Config.ok128_sound reg.2.2).1.base_lt
  let h := column d g values (a .affineBatch 0) k
  change v + toG k * (toG (h 0) +
    ((List.range (g.length-1)).map fun i => g.getD (i+1) 0 * toG (h (i+1))).sum) = _
  rw [hg,sum_range_list,affine_commute,batch_split _ pos]
  simp only [smul_eq_mul]
  congr 3
  · exact congrArg toG (column_value d zk a g hg values vals k ⟨0,pos⟩)
  · exact sum_congr rfl fun i _ => congrArg (fun x => g.getD (i.val+1) 0 * toG x)
      (column_value d zk a g hg values vals k (succ' c i))

#print axioms column_value
#print axioms affine_commute
#print axioms wire_claim
end StarkGen.FiatShamir.Discharge.Rust
