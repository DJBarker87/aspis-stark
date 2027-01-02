import StarkGen.Bytecode.PrefixPadding

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset Polynomial
open scoped Classical
variable {d : Description} {M F K I : Type} [Field M] [Field F] [Algebra M F] [Field K]
local notation "cfg" => cfgOf d
variable (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K)
local notation "A" => airOf d input bit ξ D (verifierZk d)
local notation "R" => relOf d input bit ξ D (verifierZk d)

theorem clean_rows (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (w : IOP.Witness cfg M) (hw : IOP.Valid cfg R w)
    (b : Helpers cfg → Column cfg F) (p : Pads d M F) (z : IOP.Challenges F)
    (r : IOP.Row cfg) (j : Fin (cfg).lanes) (hj : j.val < width d) :
    (A).rows z (trace (fill (w,b) p)) r j = 0 := by
  have h := hw.1 r ⟨j.val,hj⟩
  obtain ⟨g,hg,hc⟩ := s8_clean sc.1 j.val hj
  simp only [relOf,airOf,Fin.castLEEmb] at h ⊢
  cases hr : padding d r
  · simp only [hr,Bool.false_eq_true,ite_false] at h ⊢
    rw [← h,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
    congr 1
    refine (run_agree d (fun _ => False) (fun _ => False) False (fun h => h.elim) _ _ ?_ reg.1).cs
      j.val g hg (Tag.ok_of_isClean hc)
    refine ⟨rfl,rfl,rfl,rfl,fun o c hc => ?_,fun _ h => h.elim⟩
    have hb : c < (cfg).base := hc.resolve_right id
    have hl : c < (cfg).cols := by have := (reserved reg hm).1; omega
    by_cases ho : o < d.shape.nOpen
    · simp only [termEnv,claimsOf,claimAt,ho,hl,ite_true,dite_true]
      apply sum_congr rfl
      intro s _
      by_cases hs : freeRow d (rowIdx s)
      · rw [free_weight reg hm r s hr hs o ho,mul_zero,mul_zero]
      simp [trace,fill,liftBase,free,hb,hs,emb]
    · simp [termEnv,claimsOf,ho]
  · rfl

theorem balanced_of_rows (reg : Registered d) (sc : Scope d)
    (t : Tape d M F) (z : Coins cfg F)
    (build : IOP.Witness cfg M → Helpers cfg → Column cfg F) (w : IOP.Witness cfg M)
    (rows : ∀ p r j, (A).rows z.copy (trace (fill (w,build w) p)) r j = 0)
    (sums : ∀ p j, (A).sums (trace (fill (w,build w) p)) j = 0) :
    Balanced d input bit ξ t z build w := by
  intro p
  let tr := trace (fill (w,build w) p)
  have row (r : IOP.Row cfg) : (A).rows z.copy tr r = 0 := funext (rows p r)
  have h := helper_total input bit ξ tr z.copy z.theta z.zeta z.mu t.eta D
    (verifierZk d) reg.1 reg.2.1 sc.1 sc.2.1 0
  have s : Fin.cons (0:F) ((A).sums tr) = (0 : Fin ((cfg).helpers+1) → F) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact sums p j
  rw [s] at h
  simp only [map_zero,eval_zero,zero_add] at h
  change (∑ b : IOP.Bits cfg, t.eta * result d
    (atPoint input bit ξ tr z.copy z.theta z.zeta z.mu t.eta (boolPt b))) = 0
  rw [← mul_sum]
  simp only [gate_bit input bit ξ tr z.copy z.theta z.zeta z.mu t.eta reg.1,
    row_at input bit ξ tr z.copy z.theta z.zeta z.mu t.eta D (verifierZk d) reg.1 reg.2.1 sc.1,
    row,map_zero,eval_zero,mul_zero,zero_add]
  rw [← h,mul_zero]

theorem balanced_empty (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (ht : d.tables.length = 0)
    (t : Tape d M F) (z : Coins cfg F)
    (w : IOP.Witness cfg M) (hw : IOP.Valid cfg R w) :
    Balanced d input bit ξ t z 0 w := by
  apply balanced_of_rows input bit ξ D reg sc t z
  · intro p r j
    apply clean_rows input bit ξ D reg sc hm emb w hw
    rw [width,ite_eq_left ht,tag_count reg.1]
    exact lt_min j.isLt j.isLt
  · intro p j
    have := no_table_count reg.1 ht
    exact False.elim (Nat.not_lt_zero _ (j.isLt.trans_le this.le))

#print axioms clean_rows
#print axioms balanced_of_rows
#print axioms balanced_empty
end StarkGen.Zk.Prefix
