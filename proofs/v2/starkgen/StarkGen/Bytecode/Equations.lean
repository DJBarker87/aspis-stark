import StarkGen.Bytecode.Observed

open Polynomial Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {d : Description} {a : Site} {E B K I₂ : Type} [Field E] [Field B] [Field K]

theorem lookup_ch (hv : validOk d = true) (ha : Ready d a) (e : Env E) (j : ℕ) (hj : j < 2) :
    let q := regsAt d a e
    let r := a.reps.getD j default
    q r.lam = e.ch (2*j) ∧ q r.chi = e.ch (2*j+1) := by
  have h := ha.good
  simp only [Site.good,logupGood,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨⟨hl,hc⟩,_⟩ := h.2.2 _ hj
  intro q r
  have h1 := pre_tracked hv ha.unique e r.lam
  have h2 := pre_tracked hv ha.unique e r.chi
  rw [hl] at h1
  rw [hc] at h2
  exact ⟨h1,h2⟩

theorem helper_diff (hv : validOk d = true) (ha : Ready d a) (e f : Env E)
    (h : EnvAgree d (fun _ => True) (fun _ => False) e f) (j : ℕ) (hj : j < 2) :
    let q := regsAt d a e
    let u := helperTerm d (beforeTail d f).regs
    u (2*j) - u (2*j+1) = q a.act * q (a.reps.getD j default).h := by
  intro q u
  have he (k : ℕ) : u k = helperTerm d (beforeTail d e).regs k := (helper_agree hv ha e f h k).symm
  have h1 : (beforeTail d e).regs a.act = q a.act := ha.preserved _ _ (by simp [operands,Site.recOf])
  have h2 : (beforeTail d e).regs (a.reps.getD 0 default).h = q (a.reps.getD 0 default).h :=
    ha.preserved _ _ (by simp [operands,Site.recOf])
  have h3 : (beforeTail d e).regs (a.reps.getD 1 default).h = q (a.reps.getD 1 default).h :=
    ha.preserved _ _ (by simp [operands,Site.recOf])
  rw [he,he]
  simp only [List.getD_eq_getElem?_getD] at h2 h3
  interval_cases j <;> simp [helperTerm,a.record ha.unique,Site.recOf,h1,h2,h3] <;> ring

theorem tag_count (hv : validOk d = true) : (scope'Walk d).lanes.length = (cfgOf d).lanes := by
  let e : Env ℚ := ⟨0,0,fun _ => false,0,0,0⟩
  have h : EnvAgree d (fun _ => False) (fun _ => False) e e :=
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl, fun _ _ => rfl⟩
  exact (run_agree d _ _ False (fun h => h.elim) _ _ h hv).len₁.symm.trans (lane_count hv e)

theorem shape_slots (hv : validOk d = true) (hs : scopeOk d = true) (h8 : s8 d = true)
    (ha : Ready d a) : 2 ≤ (cfgOf d).lanes ∧ (cfgOf d).helpers = 4 := by
  have hn := (table_zero hv hs ha.unique).2
  simp only [s8,hn,ite_false,Bool.and_eq_true,decide_eq_true_eq,tag_count hv] at h8
  exact ⟨h8.1.1, a.helper_count ha.unique ha.good hv⟩

def slotsOf (c : Config) (h : 2 ≤ c.lanes ∧ c.helpers = 4) : IOP.LogUpSlots c :=
  ⟨⟨c.lanes-2,by omega⟩, ⟨c.lanes-2+1,by omega⟩, ⟨0,by omega⟩, ⟨1,by omega⟩,
    ⟨2,by omega⟩, ⟨3,by omega⟩⟩

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : IOP.Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (tr : IOP.Trace (cfgOf d) E) (t : IOP.BaseTrace (cfgOf d) E)
    (z : IOP.Challenges E)

def repCoin (z : IOP.Challenges E) (j : ℕ) := if j = 0 then z.1 else z.2

def copyLaw (A : IOP.Air (cfgOf d) I₂ E K) (bit : ℕ → Bool)
    (tr : IOP.Trace (cfgOf d) E) (t : IOP.BaseTrace (cfgOf d) E) (z : IOP.Challenges E)
    (coin : E × E) (lane : Fin (cfgOf d).lanes) (u v : Fin (cfgOf d).helpers) :=
  let L := layoutOf d bit t
  (∀ r, A.rows z tr r lane = 0) → (L.guard coin.1).eval coin.2 ≠ 0 →
    (L.numerator coin.1).eval coin.2 = (L.reduced coin.1).eval coin.2 * (A.sums tr u - A.sums tr v)

theorem cell_empty (hv : validOk d = true) (p : PairData d) (hn : d.tables.length ≠ 0)
    (r : IOP.Row (cfgOf d)) (hp : padding d r = true) (k : ℕ) : cell d r k = ∅ := by
  obtain ⟨hm,hbit⟩ := Bool.and_eq_true _ _ |>.mp hp
  have fmt : formatOk d = true := by simp only [validOk,Bool.and_eq_true] at hv; tauto
  have pre : prefixOk d = true := by
    simp only [formatOk,Bool.and_eq_true,hm,Bool.not_true,Bool.false_or] at fmt
    exact fmt.2
  have hmem : theTable d ∈ d.tables := by
    unfold theTable
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  simp only [prefixOk,Bool.and_eq_true,List.all_eq_true] at pre
  apply Finset.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨hu,_,hr⟩ := mem_filter.mp hu
  have he := List.mem_toFinset.mp hu
  have hl : number (theTable d) u < 2^(d.shape.n-1) :=
    of_decide_eq_true (pre.2 _ hmem _ he)
  rw [← hr,location,index_inverse (dim hv) (number_lt p he),Nat.testBit_lt_two_pow hl] at hbit
  contradiction

theorem one_copy [Fintype E] (hE : Nat.card E = (2^31-1)^5)
    (hv : validOk d = true) (hs : scopeOk d = true) (h8 : s8 d = true) (ha : Ready d a)
    (ht : ∀ (c : Fin (cfgOf d).base) (h : c.val < (cfgOf d).cols), t c = tr ⟨_,h⟩)
    (j : ℕ) (hj : j < 2) (lane : Fin (cfgOf d).lanes) (u v : Fin (cfgOf d).helpers)
    (hl : lane.val = (cfgOf d).lanes - 2 + j) (hu : u.val = 2*j) (hw : v.val = 2*j+1) :
    copyLaw (airOf d pub bit ξ D zk) bit tr t z (repCoin z j) lane u v := by
  unfold copyLaw
  intro L zero guard
  obtain ⟨htb,hn⟩ := table_zero hv hs ha.unique
  have p := pair_data hv hs hn
  let coin := repCoin z j
  rw [Fractions.quotient L _ guard]
  apply congrArg (_ * ·)
  have hsum (b : Bool) := (side_partition p b (contribution d bit t coin)).trans
    (sum_endpoints p bit t coin hE b)
  refine ((congrArg₂ (· - ·) (hsum true) (hsum false)).symm).trans ?_
  simp only [airOf,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  by_cases pad : padding d r = true
  · simp only [pad,ite_true,sub_self,cell_empty hv p hn r pad,sum_empty,sum_const_zero]
  simp only [pad,ite_false]
  let x := bitPt (cfgOf d).n (rowIdx r) (E := E)
  let e := atPoint pub bit ξ tr z 0 0 0 0 x
  let f := atPoint pub bit ξ tr ((0,0),0,0) 0 0 0 0 x
  have he : EnvAgree d (fun _ => True) (fun _ => False) e f :=
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl, fun _ h => h.elim⟩
  have hr : RowInputs d r tr t e := by
    refine ⟨?_,rfl,fun c h => congrFun (ht c h) r⟩
    intro i
    have hi : i.val < (cfgOf d).n := i.isLt
    simp only [e,atPoint,termEnv,hi,dite_true]; rfl
  have ho := observed hv hs ha hr
  have hz : a.out d e j = 0 := by
    have hh := a.lanes ha.unique h8 hn e
    simp only [tag_count hv] at hh
    have h0 : (run d e).cs.getD lane.val 0 = 0 := by
      have h := zero r
      simp only [airOf,pad,ite_false] at h
      exact h
    rw [hl] at h0
    interval_cases j
    · exact hh.2.1.symm.trans h0
    · exact hh.2.2.symm.trans h0
  have ht' : d.table a.tb = theTable d := by rw [htb]; rfl
  have hc : e.ch (2*j) = coin.1 ∧ e.ch (2*j+1) = coin.2 := by
    unfold coin
    interval_cases j <;> exact ⟨rfl,rfl⟩
  obtain ⟨hlam,hchi⟩ := lookup_ch hv ha e j hj
  change logupOut (d.table a.tb) e _ _ _ _ ((regsAt d a e) _) ((regsAt d a e) _) _ = 0 at hz
  rw [ht',hlam,hchi,hc.1,hc.2] at hz
  rw [hu,hw]
  exact ((helper_diff hv ha e f he j hj).trans (row_balance hv p ho coin guard _ hz)).symm

theorem copy_equations [Fintype E] (hE : Nat.card E = (2^31-1)^5)
    (hreg : Registered d) (scope : Scope d) (hn : d.tables.length ≠ 0)
    (ht : ∀ (c : Fin (cfgOf d).base) (h : c.val < (cfgOf d).cols), t c = tr ⟨_,h⟩)
    (shape : 2 ≤ (cfgOf d).lanes ∧ (cfgOf d).helpers = 4) :
    let s := slotsOf (cfgOf d) shape
    let A := airOf d pub bit ξ D zk
    copyLaw A bit tr t z z.1 s.lane₁ s.a₁ s.b₁ ∧
      copyLaw A bit tr t z z.2 s.lane₂ s.a₂ s.b₂ := by
  obtain ⟨a,ha⟩ := ready_site hreg.1 hreg.2.1 scope.1 scope.2.1 hn
  have h := one_copy pub bit ξ D zk tr t z hE hreg.1 hreg.2.1 scope.1 ha ht
  exact ⟨h 0 (by omega) _ _ _ rfl rfl rfl,h 1 (by omega) _ _ _ rfl rfl rfl⟩

theorem no_slots (hv : validOk d = true) (hn : d.tables.length = 0)
    (slots : IOP.LogUpSlots (cfgOf d)) : False :=
  Nat.not_lt_zero _ (lt_of_lt_of_eq slots.a₁.isLt (no_table_count hv hn))

#print axioms one_copy
#print axioms copy_equations
#print axioms no_slots
end StarkGen.Bytecode
