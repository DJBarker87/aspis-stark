import StarkGen.Bytecode.Scoped

/-! Additive masks for the final n(d+1) coefficient positions. The trace
is indexed in logical order, so permute the base-four digits before reading
the mask column. No spare position enters the sum. -/
open Polynomial Finset V2.Sound
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description}
local notation "cfg" => cfgOf d

def logicalIndex (d : Description) (j : ℕ) :=
  ∑ a ∈ range (d.shape.n / 2), (j / 4^a % 4) * 4^(d.shape.tau.getD a 0)

def maskIndex (d : Description) (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
    IOP.Row (cfgOf d) :=
  let c := cfgOf d
  rowOf (logicalIndex d (2^c.n - c.n * (c.dR+1) + i.val * (c.dR+1) + l.val))

def prefixZk (d : Description) : ZkWeights (cfgOf d) E K where
  weight x r := ∑ i, ∑ l : Fin ((cfgOf d).dR+1),
    if maskIndex d i l = r then x i ^ l.val else 0
  inactive _ := 0

theorem prefix_degree : MaskDegree (prefixZk d (E := E) (K := K)) := by
  intro x k r
  let p := fun (i : Fin (cfg).n) (l : Fin ((cfg).dR+1)) =>
    if maskIndex d i l = r then
      (if i = k then X else C (x i)) ^ l.val else (0 : E[X])
  refine ⟨∑ i, ∑ l, p i l, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro l _
    have le : l.val ≤ (cfg).dR := Nat.le_of_lt_succ l.isLt
    unfold p
    split_ifs <;> simp [le]
  · intro t
    simp only [prefixZk,eval_finsetSum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    by_cases h : i = k
    · subst i; simp [p,apply_ite (fun q : E[X] => q.eval t)]
    · simp [p,h,apply_ite (fun q : E[X] => q.eval t)]

def maskPoly (D : IOP.Row cfg → E) (i : Fin (cfg).n) (x : E) :=
  ∑ l : Fin ((cfg).dR+1), D (maskIndex d i l) * x ^ l.val

theorem mask_contraction (D : IOP.Row cfg → E) (x : Fin (cfg).n → E) :
    (∑ r, D r * (prefixZk d (K := K)).weight x r) =
      ∑ i, maskPoly (d := d) D i (x i) := by
  simp only [prefixZk,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [maskPoly,mul_ite]

theorem cube_one [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    {n : ℕ} (i : Fin n) (p : E → E) :
    (∑ b : Fin n → Bool, p (boolPt b i)) = (2:E)^(n-1) * (p 0 + p 1) := by
  let flip := fun b : Fin n → Bool => Function.update b i (!b i)
  have inv : Function.Involutive flip := by
    intro b
    simp [flip]
  have pair (b : Fin n → Bool) :
      p (boolPt b i) + p (boolPt (flip b) i) = p 0 + p 1 := by
    cases h : b i <;> simp [boolPt,flip,h,add_comm]
  have two : (2:E) ≠ 0 := by simpa using natCast_ne_zero hf 2 (by decide) (by decide)
  apply mul_left_cancel₀ two
  rw [two_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel ((show 1 ≤ n from Nat.zero_lt_of_lt i.isLt))]
  have he := Equiv.sum_comp (inv.toPerm flip) (fun b => p (boolPt b i))
  calc
    _ = ∑ b : Fin n → Bool, (p (boolPt b i) + p (boolPt (flip b) i)) := by
      rw [sum_add_distrib]; exact congrArg (_ + ·) he.symm
    _ = _ := by simp [pair, mul_add]

theorem mask_column (hs : scopeOk d = true) : d.protocol.maskCol < (cfg).cols := by
  simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at hs
  change d.protocol.maskCol < d.shape.nBase + d.shape.nC2 + d.shape.nC1
  omega

theorem prefix_total [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (hs : scopeOk d = true) (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry cfg I₂ B E K) (t : IOP.Trace cfg E) :
    let p := maskPoly (d := d) (t ⟨_,mask_column hs⟩)
    (airOf d pub bit ξ D (prefixZk d)).maskTotal t =
      (2:E)^((cfg).n-1) * ∑ i, (p i 0 + p i 1) := by
  intro p
  simp only [airOf, maskAt, dite_eq_left (mask_column hs),mask_contraction]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun i _ => cube_one hf i (p i))

def verifierZk (d : Description) : ZkWeights (cfgOf d) E K :=
  if d.masked then prefixZk d else ⟨fun _ _ => 0, fun _ => 0⟩

theorem verifier_degree : MaskDegree (verifierZk d (E := E) (K := K)) := by
  unfold verifierZk
  split
  · exact prefix_degree
  · exact fun _ _ _ => Slice.const 0

theorem verifier_inactive (r : IOP.Row cfg) : (verifierZk d (E := E) (K := K)).inactive r = 0 := by
  unfold verifierZk; split <;> rfl

theorem padding_iff (hv : validOk d = true) (hm : d.masked = true) (r : IOP.Row cfg) :
    padding d r = false ↔ rowIdx r < 2^(d.shape.n-1) := by
  simp only [padding,hm,Bool.true_and]
  refine ⟨fun h => ?_, Nat.testBit_lt_two_pow⟩
  by_contra! le
  have hn : 4 ≤ d.shape.n := dim hv
  have lt : rowIdx r < 2^(d.shape.n-1+1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact row_lt (dim hv) r
  rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt le lt] at h
  contradiction

#print axioms padding_iff
#print axioms prefix_degree
#print axioms mask_contraction
#print axioms prefix_total
#print axioms verifier_degree
#print axioms verifier_inactive
end StarkGen.Bytecode
