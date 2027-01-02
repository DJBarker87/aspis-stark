import StarkGen.Bytecode.Cube

open Polynomial Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description} {n : ℕ}

theorem lanes_ok (h8 : s8 d = true) (g : Tag) (hg : g ∈ (scope'Walk d).lanes) :
    g.ok d (fun _ => True) (fun i => i < 4) True := by
  unfold s8 at h8
  split at h8
  · exact Tag.ok_of_isClean (List.all_eq_true.mp h8 _ hg)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h8
    let l := (scope'Walk d).lanes
    have hmem : g ∈ l.take (l.length-2) ++ l.drop (l.length-2) := by simpa using hg
    rcases List.mem_append.mp hmem with hm | hm
    · exact Tag.ok_of_isClean (List.all_eq_true.mp h8.1.2 _ hm)
    · rw [show l.drop (l.length-2) = _ from h8.2] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> trivial

theorem lanes_agree (hv : validOk d = true) (h8 : s8 d = true) (e f : Env E)
    (h : EnvAgree d (fun _ => True) (fun i => i < 4) e f) : (run d e).cs = (run d f).cs := by
  have he := run_agree d _ _ True (fun _ => ⟨fun _ => trivial,fun _ h => h⟩) e f h hv
  apply List.ext_getElem?
  intro j
  by_cases hj : j < (scope'Walk d).lanes.length
  · exact he.cs _ _ (List.getElem?_eq_getElem hj) (lanes_ok h8 _ (List.getElem_mem hj))
  · rw [List.getElem?_eq_none (by rw [he.len₁]; omega),List.getElem?_eq_none (by rw [he.len₂]; omega)]

theorem lane_count (hv : validOk d = true) (e : Env E) :
    (run d e).cs.length = (cfgOf d).lanes := by
  have aux (l : List Instr) (w : Walk) (s : State E) (h : s.cs.length = w.nEmit) :
      (l.foldl (step d e) s).cs.length = (l.foldl (walkStep d) w).nEmit := by
    induction l generalizing w s with
    | nil => exact h
    | cons ins l ih =>
      apply ih (walkStep d w ins) (step d e s ins)
      rw [cs_step]
      cases ins <;> simp only [List.length_append,List.length_cons,List.length_nil,h] <;> rfl
  have he : d.protocol.lanes = (walk d).nEmit := by
    simp only [validOk,Bool.and_eq_true,beq_iff_eq] at hv
    exact hv.1.1.1.2
  exact (aux d.code Walk.init State.init rfl).trans he.symm

theorem indices (hs : scopeOk d = true) :
    d.protocol.thetaIndex = 4 ∧ d.protocol.zc = 5 ∧ d.protocol.zk = true := by
  simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at hs
  tauto

theorem mu_ch (z : IOP.Challenges E) (θ : E) (ζ : Fin n → E) (μ η : E) :
    chOf n z θ ζ μ η (n + 5) = μ := by
  simp [chOf, show ¬(5 ≤ n + 5 ∧ n+5-5 < n) by omega]

theorem zeta_ch (z : IOP.Challenges E) (θ : E) (ζ : Fin n → E) (μ η : E) (j : Fin n) :
    chOf n z θ ζ μ η (5 + j.val) = ζ j := by
  simp only [chOf]; split_ifs <;> first | omega | congr 1; ext; simp

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (tr : IOP.Trace (cfgOf d) E) (z : IOP.Challenges E) (θ : E) (ζ : Fin (cfgOf d).n → E) (μ η : E)

def atPoint (x : Fin (cfgOf d).n → E) :=
  termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n z θ ζ μ η) x (claimsOf d tr x)

theorem eq_bit (hs : scopeOk d = true) (b : IOP.Bits (cfgOf d)) :
    eqZeta d (atPoint pub bit ξ tr z θ ζ μ η (boolPt b)) =
      ∏ j, weightAt ζ (cfgOf d).n b (fun _ => false) j := by
  rw [eqZeta]
  change (∏ j ∈ range (cfgOf d).n, _) = _
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  have hj : j.val < (cfgOf d).n := j.isLt
  simp only [atPoint,termEnv,(indices hs).2.1,zeta_ch,hj,dite_true,weightAt,ite_true,boolPt]
  cases b j <;> simp <;> ring

variable (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)

theorem row_at (hv : validOk d = true) (hs : scopeOk d = true) (h8 : s8 d = true)
    (b : IOP.Bits (cfgOf d)) :
    let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
    (if padding d ((rowBits (dim hv)).symm b) then 0 else
      combine (e.ch d.protocol.thetaIndex) (run d e).cs) =
      (ofFn (cfgOf d).lanes ((airOf d pub bit ξ D zk).rows z tr ((rowBits (dim hv)).symm b))).eval θ := by
  intro e
  let f := atPoint pub bit ξ tr z 0 0 0 0 (boolPt b)
  have h : EnvAgree d (fun _ => True) (fun i => i < 4) e f := by
    refine ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun i hi => ?_⟩
    interval_cases i <;> rfl
  have hθ : e.ch d.protocol.thetaIndex = θ := by rw [(indices hs).1]; rfl
  rw [hθ, lanes_agree hv h8 e f h, combine_eval θ _ (lane_count hv f)]
  simp only [airOf,bool_row]
  split
  · simp [ofFn_eq_sum_monomial]
  · rfl

def summand (x : Fin (cfgOf d).n → E) :=
  maskAt d zk tr x + η * result d (atPoint pub bit ξ tr z θ ζ μ η x)

theorem helper_total (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) (a : E) :
    (ofFn ((cfgOf d).helpers + 1) (Fin.cons a ((airOf d pub bit ξ D zk).sums tr))).eval μ =
      a + ∑ b : IOP.Bits (cfgOf d),
        if padding d ((rowBits (dim hv)).symm b) then 0 else (run d (atPoint pub bit ξ tr z θ ζ μ η (boolPt b))).ss.sum := by
  rw [ofFn_eq_sum_monomial,eval_finsetSum,Fin.sum_univ_succ]
  simp only [eval_monomial,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ]
  congr 1
  simp only [airOf, sum_mul]
  rw [sum_comm, ← Equiv.sum_comp (rowBits (dim hv)).symm]
  refine sum_congr rfl fun b _ => ?_
  rw [bool_row]
  let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
  let f := atPoint pub bit ξ tr ((0,0),0,0) 0 0 0 0 (boolPt b)
  have h : EnvAgree d (fun _ => True) (fun _ => False) e f :=
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ h => h.elim⟩
  have he : e.ch (d.shape.n + 5) = μ := mu_ch z θ ζ μ η
  by_cases pad : padding d ((rowBits (dim hv)).symm b) = true
  · simp [pad]
  simp only [pad,ite_false]
  exact (by rw [sum_point hv hs h8 h9 e f h, he]; rfl)

theorem below_bool (A j : ℕ) (ha : A ≤ 2^n) (hj : j < 2^n) :
    below A (bitPt n j : Fin n → E) = if j < A then 1 else 0 := by
  unfold below
  rw [sum_congr (g := fun k => if k = j then (1:E) else 0) rfl
    (fun k hk => eq_indicator ((mem_range.mp hk).trans_le ha) hj)]
  simp

theorem run_bool (rs : List (ℕ × ℕ)) (ok : orderedRows n rs = true)
    (j : ℕ) (hj : j < 2^n) :
    runGate rs (bitPt n j : Fin n → E) = if containsRow rs j then 1 else 0 := by
  simp only [orderedRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  induction rs with
  | nil => simp [runGate,containsRow]
  | cons p ps ih =>
    obtain ⟨l,u⟩ := ok.1 p List.mem_cons_self
    obtain ⟨gap,tail⟩ := List.pairwise_cons.mp ok.2
    have rec' := ih ⟨fun q h => ok.1 q (List.mem_cons_of_mem _ h),tail⟩
    change below p.2 _ - below p.1 _ + runGate ps _ = _
    rw [below_bool _ _ u.le hj,below_bool _ _ (l.trans u).le hj,rec']
    have single : j < p.2 → containsRow ps j = false := by
      intro h
      simp only [containsRow,List.any_eq_false]
      intro q hq
      have := gap q hq
      simp [not_le.mpr (h.trans this)]
    have eq : containsRow (p::ps) j = ((decide (p.1 ≤ j) && decide (j < p.2)) ||
        containsRow ps j) := by simp [containsRow]
    rw [eq]
    by_cases h : j < p.2
    · rw [single h]
      by_cases k : j < p.1
      · simp [k,h,not_le.mpr k]
      · simp [k,h,le_of_not_gt k]
    · simp [h,not_lt.mpr (l.le.trans (le_of_not_gt h))]

theorem gate_bit (hv : validOk d = true) (b : IOP.Bits (cfgOf d)) :
    let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
    let pad := padding d ((rowBits (dim hv)).symm b)
    result d e =
      eqZeta d e * (if pad then 0 else combine (e.ch d.protocol.thetaIndex) (run d e).cs) +
        (if pad then 0 else (run d e).ss.sum) := by
  intro e pad
  have he : (fun i : Fin d.shape.n => e.alpha i.val) =
      bitPt (cfgOf d).n (rowIdx ((rowBits (dim hv)).symm b)) := by
    rw [bool_row]
    funext i
    simp only [e,atPoint,termEnv,show i.val < (cfgOf d).n from i.isLt,dite_true]; rfl
  by_cases hm : d.masked = true
  · have hg := run_bool _ (valid_rows hv hm) _ (row_lt (dim hv) ((rowBits (dim hv)).symm b)) (E := E)
    change (fun i : Fin d.shape.n => e.alpha i.val) = bitPt d.shape.n (rowIdx ((rowBits (dim hv)).symm b)) at he
    simp only [result,hm,ite_true,he,hg,pad,padding,Bool.true_and]
    cases containsRow (intervals d) (rowIdx ((rowBits (dim hv)).symm b)) <;> simp
  · simp [result,hm,pad,padding]

theorem boolean_total (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) :
    let A := airOf d pub bit ξ D zk
    let rows := fun b => (ofFn (cfgOf d).lanes (A.rows z tr ((rowBits (dim hv)).symm b))).eval θ
    (∑ b : IOP.Bits (cfgOf d), summand pub bit ξ tr z θ ζ μ η zk (boolPt b)) =
      A.maskTotal tr + (ofFn ((cfgOf d).helpers + 1) (Fin.cons
        (contract ζ rows (cfgOf d).n (fun _ => false)) (A.sums tr))).eval μ * η := by
  intro A rows
  unfold summand
  simp only [gate_bit pub bit ξ tr z θ ζ μ η hv]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    helper_total pub bit ξ tr z θ ζ μ η D zk hv hs h8 h9, mul_comm η,
    expand_contract _ _ _ le_rfl]
  congr 3
  apply sum_congr rfl
  intro b _
  rw [eq_bit pub bit ξ tr z θ ζ μ η hs, row_at pub bit ξ tr z θ ζ μ η D zk hv hs h8, mul_comm]

#print axioms below_bool
#print axioms run_bool
#print axioms gate_bit
#print axioms boolean_total
end StarkGen.Bytecode
