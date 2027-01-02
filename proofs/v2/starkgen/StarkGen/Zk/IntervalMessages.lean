import StarkGen.Bytecode.Prefix
import StarkGen.Zk.Basis
import StarkGen.Zk.FixedTape

/-! Specialisation to one cut. The charge is explicit so the endpoint can
also be varied independently of the registered layout. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]
variable {d : Description} {n : ℕ}
local notation "cfg" => cfgOf d

def intervalResult (A : ℕ) (d : Description) (e : Env E) :=
  below A (fun i : Fin d.shape.n => e.alpha i.val) *
    (eqZeta d e * combine (e.ch d.protocol.thetaIndex) (run d e).cs + (run d e).ss.sum)

def intervalAir (A : ℕ) (d : Description) (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K) :
    IOP.Air (cfgOf d) I₂ E K :=
  { airOf d pub bit ξ D zk with
    terminal z θ ζ μ η α a :=
      let cl : ℕ → ℕ → E := fun o col =>
        if h : o < d.shape.nOpen ∧ col < (cfgOf d).cols then
          a ⟨o, lt_of_lt_of_le h.1 (nOpen_le d)⟩ ⟨col, h.2⟩ else 0
      let mk : E := if h : d.shape.nOpen < (cfgOf d).openings ∧ d.protocol.maskCol < (cfgOf d).cols then
        a ⟨d.shape.nOpen, h.1⟩ ⟨d.protocol.maskCol, h.2⟩ else 0
      mk + η * intervalResult A d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n z θ ζ μ η) α cl)
    rows z t r i :=
      let x : Fin (cfgOf d).n → E := bitPt (cfgOf d).n (rowIdx r)
      if decide (A ≤ rowIdx r) then 0 else ((run d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n z 0 0 0 0) x
        (claimsOf d t x))).cs).getD i.val 0
    sums t j := ∑ r : IOP.Row (cfgOf d),
      let x : Fin (cfgOf d).n → E := bitPt (cfgOf d).n (rowIdx r)
      if decide (A ≤ rowIdx r) then 0 else helperTerm d (beforeTail d (termEnv pub bit ξ (cfgOf d).n (chOf (cfgOf d).n ((0, 0), 0, 0) 0 0 0 0) x
        (claimsOf d t x))).regs j.val }

theorem interval_charge (A : ℕ) (hm : d.masked = true) (hi : intervals d = [(0,A)])
    (i : Fin d.shape.n) : gateDegree d i.val = g A i := by
  simp [gateDegree,hm,hi,aligned,g]

theorem interval_result (A : ℕ) (hm : d.masked = true) (hi : intervals d = [(0,A)])
    (e : Env E) : result d e = intervalResult A d e := by
  simp [result,hm,hi,runGate,intervalResult,show ∀ x : Fin d.shape.n → E, below 0 x = 0 by
    intro x; simp [below]]

private theorem half_cut {k : ℕ} (h : 0 < k) (f : ℕ → E) :
    below (2^(k-1)) (fun i : Fin k => f i.val) = 1 - f 0 := by
  cases k with
  | zero => omega
  | succ k => exact below_half (fun i : Fin (k+1) => f i.val)

theorem prefix_result (hv : validOk d = true) (hm : d.masked = true)
    (hi : d.interval = false) (hr : d.activeRuns = false) (e : Env E) :
    result d e = (1 - e.alpha 0) *
      (eqZeta d e * combine (e.ch d.protocol.thetaIndex) (run d e).cs + (run d e).ss.sum) := by
  have hn : 4 ≤ d.shape.n := dim hv
  have cut : intervals d = [(0,2^(d.shape.n-1))] := by simp [intervals,hm,hi,hr]
  rw [interval_result _ hm cut,intervalResult,half_cut (by omega)]

theorem prefix_charge (hm : d.masked = true) (hi : d.interval = false)
    (hr : d.activeRuns = false) (i : Fin d.shape.n) :
    gateDegree d i.val = if i.val = 0 then 1 else 0 := by
  have cut : intervals d = [(0,2^(d.shape.n-1))] := by simp [intervals,hm,hi,hr]
  rw [interval_charge _ hm cut,g]
  by_cases h : i.val = 0
  · have lt : 2^(d.shape.n-1) < (2:ℕ)^d.shape.n :=
      pow_lt_pow_right₀ (by decide) (by omega)
    have ne : ¬ 2^d.shape.n ∣ 2^(d.shape.n-1) :=
      fun e => lt.not_ge (Nat.le_of_dvd (by positivity) e)
    simp [h,ne]
  · have dv : 2^(d.shape.n-i.val) ∣ 2^(d.shape.n-1) := pow_dvd_pow _ (by omega)
    simp [h,dv]

variable (A : ℕ) (ha : 0 < A ∧ A < 2^(cfgOf d).n)
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (tr : IOP.Trace (cfgOf d) E) (z : IOP.Challenges E) (θ : E)
    (ζ : Fin (cfgOf d).n → E) (μ η : E) (D : IOP.Geometry (cfgOf d) I₂ B E K)

def intervalSummand (x : Fin (cfg).n → E) :=
  maskAt d (prefixZk d (K := K)) tr x +
    η * intervalResult A d (atPoint pub bit ξ tr z θ ζ μ η x)

theorem interval_air (hm : d.masked = true) (hi : intervals d = [(0,A)]) :
    airOf d pub bit ξ D (prefixZk d) = intervalAir A d pub bit ξ D (prefixZk d) := by
  have pad (r : IOP.Row cfg) : padding d r = decide (A ≤ rowIdx r) := by
    by_cases h : A ≤ rowIdx r
    · simp [padding,hm,hi,containsRow,h,not_lt.mpr h]
    · simp [padding,hm,hi,containsRow,h,lt_of_not_ge h]
  simp only [intervalAir,airOf,pad,interval_result A hm hi]

theorem interval_total [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (hs : scopeOk d = true) :
    let p := maskPoly (d := d) (tr ⟨_,mask_column hs⟩)
    (intervalAir A d pub bit ξ D (prefixZk d)).maskTotal tr =
      (2:E)^((cfg).n-1) * ∑ i, (p i 0 + p i 1) :=
  prefix_total hf hs pub bit ξ D tr

include ha in
theorem interval_summand_degree (hv : validOk d = true) (h11 : s11 d = true)
    (charge : ∀ j : Fin (cfg).n,
      max ((walk d).cdeg j.val + 1) ((walk d).sdeg j.val) + g A j ≤ (cfg).dR)
    (x : Fin (cfg).n → E) (i : Fin (cfg).n) :
    Slice (cfg).dR (fun t => intervalSummand (d := d) (K := K)
      A pub bit ξ tr z θ ζ μ η (Function.update x i t)) := by
  have h := raw_degree pub bit ξ (chOf (cfg).n z θ ζ μ η) i hv h11 tr x
  have b := below_degree A ha.2.le x i
  have he (t : E) : (fun j : Fin d.shape.n =>
      (atPoint pub bit ξ tr z θ ζ μ η (Function.update x i t)).alpha j.val) =
      Function.update x i t := by
    funext j
    simp only [atPoint,termEnv,show j.val < (cfg).n from j.isLt,dite_true]; rfl
  simp only [intervalSummand,intervalResult,he]
  exact (mask_degree (d := d) tr _ prefix_degree x i).add
    (((Slice.const (n := 0) η).mul (b.mul h)).mono (by
      rw [Nat.zero_add,Nat.add_comm]; exact charge i))

private theorem cut_row_at (hv : validOk d = true) (hs : scopeOk d = true) (h8 : s8 d = true)
    (b : IOP.Bits (cfgOf d)) :
    let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
    (if decide (A ≤ rowIdx ((rowBits (dim hv)).symm b)) then 0 else
      combine (e.ch d.protocol.thetaIndex) (run d e).cs) =
      (ofFn (cfgOf d).lanes ((intervalAir A d pub bit ξ D (prefixZk d)).rows z tr ((rowBits (dim hv)).symm b))).eval θ := by
  intro e
  let f := atPoint pub bit ξ tr z 0 0 0 0 (boolPt b)
  have h : EnvAgree d (fun _ => True) (fun i => i < 4) e f := by
    refine ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun i hi => ?_⟩
    interval_cases i <;> rfl
  have hθ : e.ch d.protocol.thetaIndex = θ := by rw [(indices hs).1]; rfl
  rw [hθ, lanes_agree hv h8 e f h, combine_eval θ _ (lane_count hv f)]
  simp only [intervalAir,bool_row]
  split
  · simp [ofFn_eq_sum_monomial]
  · rfl

private theorem cut_helper_total (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) (a : E) :
    (ofFn ((cfgOf d).helpers + 1) (Fin.cons a ((intervalAir A d pub bit ξ D (prefixZk d)).sums tr))).eval μ =
      a + ∑ b : IOP.Bits (cfgOf d),
        if decide (A ≤ rowIdx ((rowBits (dim hv)).symm b)) then 0 else (run d (atPoint pub bit ξ tr z θ ζ μ η (boolPt b))).ss.sum := by
  rw [ofFn_eq_sum_monomial,eval_finsetSum,Fin.sum_univ_succ]
  simp only [eval_monomial,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ]
  congr 1
  simp only [intervalAir, sum_mul]
  rw [sum_comm, ← Equiv.sum_comp (rowBits (dim hv)).symm]
  refine sum_congr rfl fun b _ => ?_
  rw [bool_row]
  let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
  let f := atPoint pub bit ξ tr ((0,0),0,0) 0 0 0 0 (boolPt b)
  have h : EnvAgree d (fun _ => True) (fun _ => False) e f :=
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ h => h.elim⟩
  have he : e.ch (d.shape.n + 5) = μ := mu_ch z θ ζ μ η
  by_cases pad : decide (A ≤ rowIdx ((rowBits (dim hv)).symm b)) = true
  · simp only [pad,ite_true,zero_mul,sum_const_zero]
  simp only [pad]
  exact (by rw [sum_point hv hs h8 h9 e f h, he]; rfl)

include ha in
theorem interval_contraction (hv : validOk d = true) (hs : scopeOk d = true)
    (h8 : s8 d = true) (h9 : s9 d = true) :
    let H := intervalAir A d pub bit ξ D (prefixZk d)
    let rows := fun b => (ofFn (cfg).lanes (H.rows z tr ((rowBits (dim hv)).symm b))).eval θ
    (∑ b : IOP.Bits cfg, intervalSummand (d := d) (K := K)
      A pub bit ξ tr z θ ζ μ η (boolPt b)) =
      H.maskTotal tr + (ofFn ((cfg).helpers + 1) (Fin.cons
        (contract ζ rows (cfg).n (fun _ => false)) (H.sums tr))).eval μ * η := by
  intro H rows
  have cut (b : IOP.Bits cfg) :
      let e := atPoint pub bit ξ tr z θ ζ μ η (boolPt b)
      let pad := decide (A ≤ rowIdx ((rowBits (dim hv)).symm b))
      intervalResult A d e =
        eqZeta d e * (if pad then 0 else combine (e.ch d.protocol.thetaIndex) (run d e).cs) +
          (if pad then 0 else (run d e).ss.sum) := by
    intro e pad
    have he : (fun i : Fin d.shape.n => e.alpha i.val) =
        bitPt (cfg).n (rowIdx ((rowBits (dim hv)).symm b)) := by
      rw [bool_row]
      funext i
      simp only [e,atPoint,termEnv,show i.val < (cfg).n from i.isLt,dite_true]; rfl
    have gate : below A (fun i : Fin d.shape.n => e.alpha i.val) =
        if rowIdx ((rowBits (dim hv)).symm b) < A then 1 else 0 :=
      (congrArg (below A) he).trans (below_bool _ _ ha.2.le (row_lt (dim hv) _))
    rw [intervalResult,gate]
    by_cases h : A ≤ rowIdx ((rowBits (dim hv)).symm b)
    · simp [pad,h,not_lt.mpr h]
    · simp [pad,h,lt_of_not_ge h]
  simp only [intervalSummand,cut]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
    cut_helper_total A pub bit ξ tr z θ ζ μ η D hv hs h8 h9, mul_comm η,
    expand_contract _ _ _ le_rfl]
  congr 3
  apply sum_congr rfl
  intro b _
  rw [eq_bit pub bit ξ tr z θ ζ μ η hs, cut_row_at A pub bit ξ tr z θ ζ μ η D hv hs h8, mul_comm]

theorem interval_terminal (hs : scopeOk d = true)
    (x : Fin (cfg).n → E) (pts : Fin (cfg).k → E) :
    let H := intervalAir A d pub bit ξ D (prefixZk d)
    intervalSummand (d := d) (K := K) A pub bit ξ tr z θ ζ μ η x =
      H.terminal z θ ζ μ η x (trueClaims cfg D H tr x pts) := by
  intro H
  let zk := prefixZk d (E := E) (K := K)
  let a := trueClaims (cfgOf d) D (airOf d pub bit ξ D zk) tr x pts
  have op : d.shape.nOpen < (cfgOf d).openings := by
    change d.shape.nOpen < d.shape.nOpen + if d.protocol.zk then 1 else 0
    simp [(indices hs).2.2]
  have hcl : (fun o col : ℕ => if h : o < d.shape.nOpen ∧ col < (cfgOf d).cols then
      a ⟨o,lt_of_lt_of_le h.1 (nOpen_le d)⟩ ⟨col,h.2⟩ else 0) = claimsOf d tr x := by
    funext o col
    simp only [a,claimsOf,claimAt,claim_value]
    split_ifs <;> first | rfl | omega
  have hmk : (if h : d.shape.nOpen < (cfgOf d).openings ∧ d.protocol.maskCol < (cfgOf d).cols then
      a ⟨d.shape.nOpen,h.1⟩ ⟨d.protocol.maskCol,h.2⟩ else 0) = maskAt d zk tr x := by
    simp only [a,maskAt,claim_value,lt_self_iff_false,ite_false]
    split_ifs <;> first | rfl | omega
  change maskAt d zk tr x + η * intervalResult A d (atPoint pub bit ξ tr z θ ζ μ η x) = _
  unfold atPoint
  rw [← hcl, ← hmk]
  rfl

#print axioms prefix_result
#print axioms prefix_charge
#print axioms interval_air
#print axioms interval_result
#print axioms interval_charge
#print axioms interval_total
#print axioms interval_summand_degree
#print axioms interval_contraction
#print axioms interval_terminal
end StarkGen.Bytecode

namespace StarkGen.Zk
open V2.ZK
variable {M F Y : Type} [Field M] [Field F] [Fintype M] [Fintype F]
variable {n d a e l h p q : ℕ}
local notation "I" => Fin n
local notation "J" => Fin d
local notation "X" => Fin (2^n) → F
local notation "O" => Fin (p+4*q) → F
local notation "P" => (Fin l → Fin (2^n-a-e) → M) × (Fin h → Fin (2^n-a-e) → F)
local notation "A" => Fin (l+h) → O
local notation "S" => Fin (2^n-n*(d+1)) → F
local notation "D" => Fin (p-1+4*q) → F
local notation "R" => Rounds F I J
local notation "Z" => Masks F I J
local notation "Q" => X × X
local notation "c" => (2:F)^(n-1)
local notation "b" => fun i : I => (2:F)^(n-1-Fin.val i)

theorem interval_fixedTape (hn : 0 < n) (ha : 0 < a ∧ a+e < 2^n)
    (hp : 1 ≤ p) (two : (2:F) ≠ 0)
    (u v w y : F) (det : u*y ≠ v*w)
    (pad : P →+ A) (active : A) (offset : P → I → J → F)
    (spare : S →+ D) (selected : Z → D) (mask : Z → F)
    (T : X →+ O) (other : P → Z → S → Q)
    (terminal : A → R → F) (aggregate : A → D → F → O × O)
    (render : View A R D F O Q → Y)
    (paddingRank : Function.Surjective pad) (spareRank : Function.Surjective spare)
    (endClaim : ∀ r m, mask m = terminal (pad r + active)
      (roundMap c b m + (0, offset r)))
    (batch : ∀ r m s, project T (uvBasis u v w y det) (other r m s) =
      aggregate (pad r + active) (spare s + selected m) (mask m)) :
    real pad active c b offset spare selected mask T (uvBasis u v w y det) other render =
      simulate T (uvBasis u v w y det) terminal aggregate render :=
  fixedTape _ _ _ _ _ _ _ _ _ _ _ _ _ _ paddingRank spareRank ⟨0,hn⟩
    (pow_ne_zero _ two) (fun _ => pow_ne_zero _ two) two endClaim batch

#print axioms interval_fixedTape
end StarkGen.Zk
