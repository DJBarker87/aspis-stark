import StarkGen.FiatShamir.Discharge.TestEquivField

/-! Structural equality proofs (part 2): bytecode VM (`VM.*`), constraint
evaluation, semantic read, checked rows, and the verifier entrypoints
(`verifyWith`, `verifyReport`, `verifyInner`, `modeReport`, `modeInner`). -/

open V2.Sound V2.Cost V2.Sound.RO StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Executable
open Rust

/-! ## 6. Bytecode VM (`VM.*`) and constraint evaluation -/

def mapEnv (env : Env F5) : Env V2.Sound.F where
  xi := env.xi.toF
  pub := fun i => (env.pub i).toF
  bit := env.bit
  claims := fun o c => (env.claims o c).toF
  alpha := fun i => (env.alpha i).toF
  ch := fun i => (env.ch i).toF

def mapState (s : State F5) : State V2.Sound.F where
  regs := fun i => (s.regs i).toF
  cs := s.cs.map F5.toF
  ss := s.ss.map F5.toF

theorem VM.State.init_eq : mapState VM.State.init = Bytecode.State.init := by
  unfold mapState VM.State.init Bytecode.State.init
  congr 1
  funext i; by_cases h : i = 1 <;> simp [h]

theorem VM.State.set_eq (s : State F5) (d : ℕ) (v : F5) :
    mapState (VM.State.set s d v) = Bytecode.State.set (mapState s) d v.toF := by
  unfold mapState VM.State.set Bytecode.State.set
  congr 1
  funext i
  by_cases h : i = d <;> simp [Function.update, h]

theorem VM.State.setBlock_eq (s : State F5) (d m : ℕ) (f : ℕ → F5) :
    mapState (VM.State.setBlock s d m f) =
      Bytecode.State.setBlock (mapState s) d m (fun i => (f i).toF) := by
  unfold mapState VM.State.setBlock Bytecode.State.setBlock
  congr 1
  funext i
  by_cases h : d ≤ i ∧ i < d + m <;> simp [h]

theorem VM.pack4_eq (ξ a b c e : F5) :
    (VM.pack4 ξ a b c e).toF = Bytecode.pack4 ξ.toF a.toF b.toF c.toF e.toF := by
  simp [VM.pack4, Bytecode.pack4]

theorem VM.pick_eq (b : Bool) (x : F5) :
    (VM.pick b x).toF = Bytecode.pick b x.toF := by
  unfold VM.pick Bytecode.pick; cases b <;> simp

theorem VM.eqRow_eq (x : ℕ → F5) (n r : ℕ) :
    (VM.eqRow x n r).toF = Bytecode.eqRow (fun i => (x i).toF) n r := by
  unfold VM.eqRow Bytecode.eqRow
  rw [prodL_range_toF]
  refine Finset.prod_congr rfl fun j _ => VM.pick_eq _ _

theorem VM.selprodAt_eq (x : ℕ → F5) (first len i : ℕ) :
    (VM.selprodAt x first len i).toF = Bytecode.selprodAt (fun j => (x j).toF) first len i := by
  unfold VM.selprodAt Bytecode.selprodAt
  rw [prodL_range_toF]
  refine Finset.prod_congr rfl fun j _ => VM.pick_eq _ _

theorem VM.combine_eq (θ : F5) (cs : List F5) :
    (VM.combine θ cs).toF = Bytecode.combine θ.toF (cs.map F5.toF) := by
  induction cs with
  | nil => exact toF_zero
  | cons c cs ih => simp [VM.combine, Bytecode.combine, ih]

theorem VM.sref_eq (env : Env F5) (r : SRef) :
    (VM.sref env r).toF = Bytecode.sref (mapEnv env) r := by
  cases r <;> simp [VM.sref, Bytecode.sref, mapEnv]

theorem VM.bref_eq (d : Description) (env : Env F5) (r : BRef) (i : ℕ) :
    (VM.bref d env r i).toF = Bytecode.bref d (mapEnv env) r i := by
  cases r <;> simp [VM.bref, Bytecode.bref, mapEnv]

theorem VM.sbox_eq (y : F5) : (VM.sbox y).toF = Bytecode.sbox y.toF := by
  simp [VM.sbox, Bytecode.sbox]

theorem VM.m4_eq (a b c e : F5) (k : Fin 4) :
    (VM.m4 a b c e k).toF = Bytecode.m4 a.toF b.toF c.toF e.toF k := by
  fin_cases k <;> simp [VM.m4, Bytecode.m4]

private def stOfArr (a : Array F5) : Fin 24 → V2.Sound.F := fun i => (a.getD i.val 0).toF

private theorem getD_ofFn_fin {n : ℕ} (f : Fin n → F5) (i : Fin n) :
    (Array.ofFn f).getD i.val 0 = f i := by
  simp [Array.getD_eq_getD_getElem?, i.isLt]

theorem VM.m4AtA_eq (t : Array F5) (g : Fin 6) (k : Fin 4) :
    (VM.m4AtA t g k).toF = Bytecode.m4At (stOfArr t) g k := by
  unfold VM.m4AtA Bytecode.m4At stOfArr lane
  simpa using VM.m4_eq _ _ _ _ k

theorem VM.extLA_eq (t : Array F5) :
    stOfArr (VM.extLA t) = Bytecode.extL (stOfArr t) := by
  funext i
  unfold stOfArr VM.extLA Bytecode.extL
  rw [getD_ofFn_fin]
  simp only [toF_add, Array.getElem_ofFn, sumL_finRange_toF, VM.m4AtA_eq]
  rfl

theorem VM.intLA_eq (P : Poseidon2) (t : Array F5) :
    stOfArr (VM.intLA P t) = Bytecode.intL P (stOfArr t) := by
  funext i
  unfold stOfArr VM.intLA Bytecode.intL
  rw [getD_ofFn_fin]
  split_ifs with h
  · rw [toF_sub, sumL_finRange_toF, toF_mul, toF_ofNat]
    have hi0 : i = 0 := Fin.ext h
    subst hi0; rfl
  · rw [toF_add, sumL_finRange_toF, toF_mul, toF_pow, toF_ofNat]

theorem VM.fullStepA_eq (c t : Array F5) :
    stOfArr (VM.fullStepA c t) = Bytecode.fullStep (stOfArr c) (stOfArr t) := by
  unfold VM.fullStepA Bytecode.fullStep
  rw [VM.extLA_eq]
  congr 1; funext i
  unfold stOfArr
  rw [getD_ofFn_fin, VM.sbox_eq, toF_add]

theorem VM.packedA_eq (ξ : F5) (t : Array F5) (g : Fin 6) :
    (VM.packedA ξ t g).toF = Bytecode.packed ξ.toF (stOfArr t) g := by
  unfold VM.packedA Bytecode.packed stOfArr lane
  simpa using VM.pack4_eq _ _ _ _ _

theorem VM.rcIA_eq (P : Poseidon2) (r : Fin 4) :
    stOfArr (VM.rcIA P r) = Bytecode.rcI P r := by
  funext i; unfold stOfArr VM.rcIA Bytecode.rcI; rw [getD_ofFn_fin, toF_natCast]

theorem VM.rcFA_eq (P : Poseidon2) (r : Fin 4) :
    stOfArr (VM.rcFA P r) = Bytecode.rcF P r := by
  funext i; unfold stOfArr VM.rcFA Bytecode.rcF; rw [getD_ofFn_fin, toF_natCast]

theorem VM.rcN_eq (P : Poseidon2) (j : ℕ) :
    (VM.rcN P j).toF = Bytecode.rcN P j := by
  unfold VM.rcN Bytecode.rcN; split_ifs <;> simp

theorem VM.posLeadA_eq (P : Poseidon2) (z x : Array F5) (rate : ℕ) :
    stOfArr (VM.posLeadA P z x rate) = Bytecode.posLead P (stOfArr z) (stOfArr x) rate := by
  unfold VM.posLeadA Bytecode.posLead
  rw [VM.fullStepA_eq, VM.fullStepA_eq, VM.extLA_eq, VM.rcIA_eq, VM.rcIA_eq]
  congr 3; funext i; unfold stOfArr; rw [getD_ofFn_fin]; split_ifs <;> simp

private def locOfArr (a : Array F5) : Fin 16 → V2.Sound.F := fun i => (a.getD i.val 0).toF
private def uOfArr (a : Array F5) : Fin 3 → V2.Sound.F := fun i => (a.getD i.val 0).toF

theorem VM.posC₁A_eq (P : Poseidon2) (loc : Array F5) :
    stOfArr (VM.posC₁A P loc) = Bytecode.posC₁ P (locOfArr loc) := by
  funext i; unfold stOfArr VM.posC₁A Bytecode.posC₁ locOfArr Bytecode.rcI Bytecode.rcF
  rw [getD_ofFn_fin]; simp

theorem VM.posC₂A_eq (P : Poseidon2) (loc : Array F5) :
    stOfArr (VM.posC₂A P loc) = Bytecode.posC₂ P (locOfArr loc) := by
  funext i; unfold stOfArr VM.posC₂A Bytecode.posC₂ locOfArr Bytecode.rcI Bytecode.rcF
  rw [getD_ofFn_fin]; simp

theorem VM.posFullA_eq (P : Poseidon2) (z loc : Array F5) :
    stOfArr (VM.posFullA P z loc) = Bytecode.posFull P (stOfArr z) (locOfArr loc) := by
  unfold VM.posFullA Bytecode.posFull
  rw [VM.fullStepA_eq, VM.fullStepA_eq, VM.posC₁A_eq, VM.posC₂A_eq]

theorem VM.posQA_eq (P : Poseidon2) (loc : Array F5) (j : ℕ) :
    (VM.posQA P loc j).toF = Bytecode.posQ P (locOfArr loc) j := by
  unfold VM.posQA Bytecode.posQ locOfArr
  simp [VM.rcN_eq]

theorem VM.intRoundA_eq (P : Poseidon2) (t : Array F5) (ht : t.size = 24) (y : F5) :
    stOfArr (VM.intRoundA P t y) = Bytecode.intRound P (stOfArr t) y.toF := by
  unfold VM.intRoundA Bytecode.intRound
  rw [VM.intLA_eq]
  congr 1; funext i
  unfold stOfArr
  by_cases hi : i = 0
  · subst hi
    simp [Array.getD_eq_getD_getElem?, ht, VM.sbox_eq]
  · have hne : (0 : ℕ) ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [Array.getD_eq_getD_getElem?, hne, Function.update, hi]

theorem VM.intLA_size (P : Poseidon2) (t : Array F5) : (VM.intLA P t).size = 24 := by
  simp [VM.intLA]

theorem VM.posEA_eq (P : Poseidon2) (loc : Array F5) :
    (VM.posEA P loc).toF = Bytecode.posE P (locOfArr loc) := by
  unfold VM.posEA Bytecode.posE locOfArr; simp [VM.rcN_eq]

theorem VM.posOA_eq (P : Poseidon2) (loc : Array F5) :
    (VM.posOA P loc).toF = Bytecode.posO P (locOfArr loc) := by
  unfold VM.posOA Bytecode.posO locOfArr; simp [VM.rcN_eq]

theorem VM.posDblA_eq (P : Poseidon2) (z loc : Array F5) (hz : z.size = 24) :
    stOfArr (VM.posDblA P z loc) = Bytecode.posDbl P (stOfArr z) (locOfArr loc) := by
  unfold VM.posDblA Bytecode.posDbl Bytecode.posD₁
  have hd1 : stOfArr (VM.intRoundA P z (z.getD 0 0 + VM.posEA P loc)) =
      Bytecode.intRound P (stOfArr z) (stOfArr z 0 + Bytecode.posE P (locOfArr loc)) := by
    rw [VM.intRoundA_eq P z hz, toF_add, VM.posEA_eq]; rfl
  have hsz : (VM.intRoundA P z (z.getD 0 0 + VM.posEA P loc)).size = 24 := VM.intLA_size P _
  rw [VM.intRoundA_eq P _ hsz, hd1, toF_add, VM.posOA_eq]
  have h0 : ((VM.intRoundA P z (z.getD 0 0 + VM.posEA P loc)).getD 0 0).toF =
      stOfArr (VM.intRoundA P z (z.getD 0 0 + VM.posEA P loc)) 0 := rfl
  rw [h0, hd1]

theorem VM.pos2OutA_eq (P : Poseidon2) (ξ : F5) (z s x u : Array F5) (blk : F5)
    (loc : Array F5) (rate : ℕ) (hz : z.size = 24) (g : Fin 7) :
    ((VM.pos2OutA P ξ z s x u blk loc rate).getD g.val 0).toF =
      Bytecode.pos2Out P ξ.toF (stOfArr z) (stOfArr s) (stOfArr x) (uOfArr u)
        blk.toF (locOfArr loc) rate g := by
  unfold VM.pos2OutA Bytecode.pos2Out
  rw [getD_ofFn_fin]
  dsimp only
  set t1 := VM.intRoundA P z (z.getD 0 0 + VM.posQA P loc 0)
  set t2 := VM.intRoundA P t1 (u.getD 0 0 + VM.posQA P loc 1)
  set t3 := VM.intRoundA P t2 (u.getD 1 0 + VM.posQA P loc 2)
  set qd := VM.intRoundA P t3 (u.getD 2 0 + VM.posQA P loc 3)
  have ht1 : stOfArr t1 = Bytecode.posT₁ P (stOfArr z) (locOfArr loc) := by
    unfold Bytecode.posT₁; rw [VM.intRoundA_eq P z hz, toF_add, VM.posQA_eq]; rfl
  have hs1 : t1.size = 24 := VM.intLA_size P _
  have ht2 : stOfArr t2 = Bytecode.posT₂ P (stOfArr z) (uOfArr u) (locOfArr loc) := by
    unfold Bytecode.posT₂; rw [VM.intRoundA_eq P t1 hs1, ht1, toF_add, VM.posQA_eq]; rfl
  have hs2 : t2.size = 24 := VM.intLA_size P _
  have ht3 : stOfArr t3 = Bytecode.posT₃ P (stOfArr z) (uOfArr u) (locOfArr loc) := by
    unfold Bytecode.posT₃; rw [VM.intRoundA_eq P t2 hs2, ht2, toF_add, VM.posQA_eq]; rfl
  have hs3 : t3.size = 24 := VM.intLA_size P _
  have hquad : stOfArr qd = Bytecode.posQuad P (stOfArr z) (uOfArr u) (locOfArr loc) := by
    unfold Bytecode.posQuad; rw [VM.intRoundA_eq P t3 hs3, ht3, toF_add, VM.posQA_eq]; rfl
  split_ifs with h
  · simp only [toF_mul, toF_add, toF_sub, VM.packedA_eq, VM.posLeadA_eq, VM.posFullA_eq,
      hquad, VM.posDblA_eq P z loc hz]
    rfl
  · simp only [toF_mul, toF_add, toF_sub, VM.pack4_eq, toF_zero]
    have e1 : (t1.getD 0 0).toF = Bytecode.posT₁ P (stOfArr z) (locOfArr loc) 0 := congrFun ht1 0
    have e2 : (t2.getD 0 0).toF = Bytecode.posT₂ P (stOfArr z) (uOfArr u) (locOfArr loc) 0 := congrFun ht2 0
    have e3 : (t3.getD 0 0).toF = Bytecode.posT₃ P (stOfArr z) (uOfArr u) (locOfArr loc) 0 := congrFun ht3 0
    rw [e1, e2, e3]; rfl

theorem VM.windowValue_eq (tb : Table) (zv : ℕ → F5) (w : ℕ) (lam : F5) :
    (VM.windowValue tb zv w lam).toF =
      Bytecode.windowValue tb (fun i => (zv i).toF) w lam.toF := by
  unfold VM.windowValue Bytecode.windowValue
  rw [sumL_range_toF]
  refine Finset.sum_congr rfl fun i _ => by simp

theorem VM.condVal_eq (env : Env F5) (e : Entry) :
    (VM.condVal env e).toF = Bytecode.condVal (mapEnv env) e := by
  unfold VM.condVal Bytecode.condVal mapEnv
  split_ifs <;> simp

theorem VM.entryVal_eq (tb : Table) (zv hiv lov : ℕ → F5) (lam : F5) (e : Entry) :
    (VM.entryVal tb zv hiv lov lam e).toF =
      Bytecode.entryVal tb (fun i => (zv i).toF) (fun i => (hiv i).toF)
        (fun i => (lov i).toF) lam.toF e := by
  unfold VM.entryVal Bytecode.entryVal
  simp [VM.windowValue_eq]

theorem VM.sideV_eq (tb : Table) (f : Entry → F5) (σ : ℕ) :
    (VM.sideV tb f σ).toF = Bytecode.sideV tb (fun e => (f e).toF) σ := by
  unfold VM.sideV Bytecode.sideV
  rw [list_sum_toF, List.map_map]; rfl

private theorem prodL_erase_range_toF (n σ : ℕ) (f : ℕ → F5) :
    (prodL ((List.range n).erase σ) f).toF =
      ∏ τ ∈ (Finset.range n).erase σ, (f τ).toF := by
  rw [prodL, list_prod_toF, List.map_map]
  have hnd : ((List.range n).erase σ).Nodup := (List.nodup_range).erase σ
  have hto : ((List.range n).erase σ).toFinset = (Finset.range n).erase σ := by
    ext x; simp [(List.nodup_range).mem_erase_iff]
  rw [← hto, List.prod_toFinset _ hnd]
  rfl

private theorem prodL_ico_toF (a b : ℕ) (f : ℕ → F5) :
    (prodL ((List.range b).map (a + ·)) f).toF =
      ∏ σ ∈ Finset.Ico a (a + b), (f σ).toF := by
  rw [prodL, list_prod_toF, List.map_map]
  have hnd : ((List.range b).map (a + ·)).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  have hto : ((List.range b).map (a + ·)).toFinset = Finset.Ico a (a + b) := by
    ext x; simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩
  rw [← hto, List.prod_toFinset _ hnd]; rfl

private theorem sumL_ico_toF (a b : ℕ) (f : ℕ → F5) :
    (sumL ((List.range b).map (a + ·)) f).toF =
      ∑ σ ∈ Finset.Ico a (a + b), (f σ).toF := by
  rw [sumL, list_sum_toF, List.map_map]
  have hnd : ((List.range b).map (a + ·)).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  have hto : ((List.range b).map (a + ·)).toFinset = Finset.Ico a (a + b) := by
    ext x; simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩
  rw [← hto, List.sum_toFinset _ hnd]; rfl

private theorem prodL_erase_ico_toF (a b σ : ℕ) (f : ℕ → F5) :
    (prodL (((List.range b).map (a + ·)).erase σ) f).toF =
      ∏ τ ∈ (Finset.Ico a (a + b)).erase σ, (f τ).toF := by
  rw [prodL, list_prod_toF, List.map_map]
  have hnd0 : ((List.range b).map (a + ·)).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  have hnd : (((List.range b).map (a + ·)).erase σ).Nodup := hnd0.erase σ
  have hto : (((List.range b).map (a + ·)).erase σ).toFinset = (Finset.Ico a (a + b)).erase σ := by
    ext x
    simp only [List.mem_toFinset, hnd0.mem_erase_iff, List.mem_map, List.mem_range,
      Finset.mem_erase, Finset.mem_Ico]
    constructor
    · rintro ⟨hne, k, hk, rfl⟩; exact ⟨hne, by omega, by omega⟩
    · rintro ⟨hne, h1, h2⟩; exact ⟨hne, x - a, by omega, by omega⟩
  rw [← hto, List.prod_toFinset _ hnd]; rfl

private theorem logupFinal_aux (tb : Table) (vc wc : Array F5) (v w : ℕ → V2.Sound.F)
    (hvc : ∀ σ < tb.nP + tb.nC, (vc.getD σ 0).toF = v σ)
    (hwc : ∀ σ < tb.nP + tb.nC, (wc.getD σ 0).toF = w σ)
    (act chi h : F5) :
    (let δ := fun σ => chi - vc.getD σ 0
     let P := List.range tb.nP
     let C := (List.range tb.nC).map (tb.nP + ·)
     let DP := prodL P fun σ => δ σ
     let NP := sumL P fun σ => wc.getD σ 0 * prodL (P.erase σ) fun τ => δ τ
     let DC := prodL C fun σ => δ σ
     let NC := sumL C fun σ => wc.getD σ 0 * prodL (C.erase σ) fun τ => δ τ
     act * DP * DC * (DP * (h * DC + NC) - DC * NP)).toF =
      Bytecode.logupFinal tb v w act.toF chi.toF h.toF := by
  unfold Bytecode.logupFinal
  dsimp only
  have hDP : (prodL (List.range tb.nP) fun σ => chi - vc.getD σ 0).toF =
      ∏ σ ∈ Finset.range tb.nP, (chi.toF - v σ) := by
    rw [prodL_range_toF]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    rw [toF_sub, hvc σ (by have := Finset.mem_range.mp hσ; omega)]
  have hDC : (prodL ((List.range tb.nC).map (tb.nP + ·)) fun σ => chi - vc.getD σ 0).toF =
      ∏ σ ∈ Finset.Ico tb.nP (tb.nP + tb.nC), (chi.toF - v σ) := by
    rw [prodL_ico_toF]
    refine Finset.prod_congr rfl fun σ hσ => ?_
    rw [toF_sub, hvc σ (Finset.mem_Ico.mp hσ).2]
  have hNP : (sumL (List.range tb.nP) fun σ =>
      wc.getD σ 0 * prodL ((List.range tb.nP).erase σ) fun τ => chi - vc.getD τ 0).toF =
      ∑ σ ∈ Finset.range tb.nP, w σ *
        ∏ τ ∈ (Finset.range tb.nP).erase σ, (chi.toF - v τ) := by
    rw [sumL_range_toF]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [toF_mul, hwc σ (by have := Finset.mem_range.mp hσ; omega), prodL_erase_range_toF]
    congr 1
    refine Finset.prod_congr rfl fun τ hτ => ?_
    rw [toF_sub, hvc τ (by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hτ); omega)]
  have hNC : (sumL ((List.range tb.nC).map (tb.nP + ·)) fun σ =>
      wc.getD σ 0 * prodL (((List.range tb.nC).map (tb.nP + ·)).erase σ) fun τ => chi - vc.getD τ 0).toF =
      ∑ σ ∈ Finset.Ico tb.nP (tb.nP + tb.nC), w σ *
        ∏ τ ∈ (Finset.Ico tb.nP (tb.nP + tb.nC)).erase σ, (chi.toF - v τ) := by
    rw [sumL_ico_toF]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [toF_mul, hwc σ (Finset.mem_Ico.mp hσ).2, prodL_erase_ico_toF]
    congr 1
    refine Finset.prod_congr rfl fun τ hτ => ?_
    rw [toF_sub, hvc τ (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hτ)).2]
  simp only [toF_mul, toF_sub, toF_add]
  rw [hDP, hDC, hNP, hNC]

theorem VM.logupFinal_eq (tb : Table) (v w : ℕ → F5) (act chi h : F5) :
    (VM.logupFinal tb v w act chi h).toF =
      Bytecode.logupFinal tb (fun i => (v i).toF) (fun i => (w i).toF) act.toF chi.toF h.toF := by
  unfold VM.logupFinal
  exact logupFinal_aux tb
    (Array.ofFn (n := tb.nP + tb.nC) fun i => v i.val)
    (Array.ofFn (n := tb.nP + tb.nC) fun i => w i.val)
    (fun i => (v i).toF) (fun i => (w i).toF)
    (fun σ hσ => by simp [Array.getD_eq_getD_getElem?, hσ])
    (fun σ hσ => by simp [Array.getD_eq_getD_getElem?, hσ])
    act chi h

theorem VM.logupOut_eq (tb : Table) (env : Env F5) (zv hiv lov : ℕ → F5) (act lam chi h : F5) :
    (VM.logupOut tb env zv hiv lov act lam chi h).toF =
      Bytecode.logupOut tb (mapEnv env) (fun i => (zv i).toF) (fun i => (hiv i).toF)
        (fun i => (lov i).toF) act.toF lam.toF chi.toF h.toF := by
  unfold VM.logupOut Bytecode.logupOut
  rw [VM.logupFinal_eq]
  congr 1
  · funext σ; rw [VM.sideV_eq]; congr 1; funext e; exact VM.entryVal_eq tb zv hiv lov lam e
  · funext σ; rw [VM.sideV_eq]; congr 1; funext e; simp [VM.condVal_eq]

theorem VM.step_eq (d : Description) (env : Env F5) (s : State F5) (ins : Instr) :
    mapState (VM.step d env s ins) = Bytecode.step d (mapEnv env) (mapState s) ins := by
  have hrg : ∀ i,
      (if h : i < d.nRegs then (Array.ofFn (n := d.nRegs) fun k => s.regs k.val)[i]'(by simp [h])
       else s.regs i) = s.regs i := by
    intro i; split_ifs with h <;> simp
  cases ins with
  | add t a b =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | sub t a b =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | mul t a b =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | sqr t a =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | mulc t a k =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | addc t a k =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | fma t a b c =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | sqsub t a =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState]
  | pack4 t a b c e =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq, VM.pack4_eq]; simp [mapState, mapEnv]
  | pma t acc k a b c e =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [VM.pack4_eq, mapState, mapEnv]
  | sum t rs =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq, list_sum_toF, List.map_map]
    rfl
  | lanes t ts =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq, list_sum_toF, List.map_map]
    congr 2; apply List.map_congr_left; intro q _
    simp only [Function.comp_apply]
    have hg : gateOpen (mapEnv env) q.2.2 = gateOpen env q.2.2 := by cases q.2.2 <;> rfl
    rw [hg]
    by_cases h : gateOpen env q.2.2 = true <;> simp [h, VM.sref_eq, mapState, mapEnv]
  | linc t ts =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq, list_sum_toF, List.map_map]
    congr 2; apply List.map_congr_left; intro q _
    simp [Function.comp_apply, VM.sref_eq, mapState]
  | ldcol t c o => simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapEnv]
  | ldcols t c m o => simp only [VM.step, Bytecode.step, VM.State.setBlock_eq]; simp [mapEnv]
  | ldpub t p => simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapEnv]
  | ldch t i => simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapEnv]
  | ldchs t i m => simp only [VM.step, Bytecode.step, VM.State.setBlock_eq]; simp [mapEnv]
  | ldk t k => simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp
  | mulp t a p => simp only [VM.step, Bytecode.step, VM.State.set_eq]; simp [mapState, mapEnv]
  | sel t p a b =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]
    congr 1; simp only [mapEnv, mapState]; by_cases h : env.bit p = true <;> simp [h]
  | emit a => simp [VM.step, Bytecode.step, mapState]
  | emitsum a => simp [VM.step, Bytecode.step, mapState]
  | selprod t first len =>
    simp only [VM.step, Bytecode.step, VM.State.setBlock_eq]
    congr 1; funext i; exact VM.selprodAt_eq env.alpha first len i
  | rowsel t r =>
    simp only [VM.step, Bytecode.step, VM.State.set_eq]
    congr 1; exact VM.eqRow_eq env.alpha d.shape.n r
  | selsum t set hi lo =>
    simp only [VM.step, Bytecode.step, hrg, VM.State.set_eq]
    congr 1
    rw [list_sum_toF, List.map_map]
    congr 1; apply List.map_congr_left; intro g _
    simp [Function.comp_def, list_sum_toF, List.map_map, mapState]
  | dots t k flag ts =>
    simp only [VM.step, Bytecode.step, hrg, VM.State.setBlock_eq]
    congr 1; funext i
    have hfilt : (ts.filter fun q => gateOpen env q.gate) =
        (ts.filter fun q => gateOpen (mapEnv env) q.gate) := by
      apply List.filter_congr; intro q _; cases q.gate <;> rfl
    rw [hfilt]
    split_ifs <;> simp [list_sum_toF, List.map_map, Function.comp_def, VM.bref_eq, mapState]
  | pos2 t z s' x u blk loc rate =>
    simp only [VM.step, Bytecode.step]
    cases d.poseidon with
    | none => rfl
    | some P =>
      simp only [hrg]
      rw [VM.State.setBlock_eq]
      congr 1; funext g
      set za := Array.ofFn (n := 24) fun i => s.regs (z + i.val)
      set sa := Array.ofFn (n := 24) fun i => s.regs (s' + i.val)
      set xa := Array.ofFn (n := 24) fun i => s.regs (x + i.val)
      set ua := Array.ofFn (n := 3) fun i => s.regs (u + i.val)
      set la := Array.ofFn (n := 16) fun i => s.regs (loc + i.val)
      by_cases hg : g < 7
      · simp only [hg, ↓reduceDIte]
        have h := VM.pos2OutA_eq P env.xi za sa xa ua (s.regs blk) la rate (by simp [za]) ⟨g, hg⟩
        have hz' : stOfArr za = fun i : Fin 24 => (mapState s).regs (z + i.val) :=
          funext fun i => by unfold stOfArr; rw [getD_ofFn_fin]; rfl
        have hs' : stOfArr sa = fun i : Fin 24 => (mapState s).regs (s' + i.val) :=
          funext fun i => by unfold stOfArr; rw [getD_ofFn_fin]; rfl
        have hx' : stOfArr xa = fun i : Fin 24 => (mapState s).regs (x + i.val) :=
          funext fun i => by unfold stOfArr; rw [getD_ofFn_fin]; rfl
        have hu' : uOfArr ua = fun i : Fin 3 => (mapState s).regs (u + i.val) :=
          funext fun i => by unfold uOfArr; rw [getD_ofFn_fin]; rfl
        have hl' : locOfArr la = fun i : Fin 16 => (mapState s).regs (loc + i.val) :=
          funext fun i => by unfold locOfArr; rw [getD_ofFn_fin]; rfl
        rw [h, hz', hs', hx', hu', hl']; rfl
      · simp only [hg, ↓reduceDIte]
        have hsz : (VM.pos2OutA P env.xi za sa xa ua (s.regs blk) la rate).size = 7 := by
          simp [VM.pos2OutA]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
        exact toF_zero
  | logup t tbl z hi lo act reps =>
    simp only [VM.step, Bytecode.step, hrg, VM.State.setBlock_eq]
    congr 1; funext j
    exact VM.logupOut_eq _ env _ _ _ _ _ _ _

theorem VM.run_eq (d : Description) (env : Env F5) :
    mapState (VM.run d env) = Bytecode.run d (mapEnv env) := by
  unfold VM.run Bytecode.run
  have hfold : ∀ (cs : List Instr) (s : State F5),
      mapState (cs.foldl (VM.step d env) s) =
        cs.foldl (Bytecode.step d (mapEnv env)) (mapState s) := by
    intro cs; induction cs with
    | nil => intro s; rfl
    | cons ins rest ih =>
      intro s; simp only [List.foldl_cons, ih, VM.step_eq]
  rw [hfold, VM.State.init_eq]

theorem VM.eqZeta_eq (d : Description) (env : Env F5) :
    (VM.eqZeta d env).toF = Bytecode.eqZeta d (mapEnv env) := by
  unfold VM.eqZeta Bytecode.eqZeta
  rw [prodL_range_toF]
  refine Finset.prod_congr rfl fun j _ => by simp [mapEnv]

theorem VM.eqAt_eq (n : ℕ) (y : Fin n → F5) (k : ℕ) :
    (VM.eqAt n y k).toF = Bytecode.eqAt n (fun i => (y i).toF) k := by
  unfold VM.eqAt Bytecode.eqAt
  rw [prodL_finRange_toF]
  refine Finset.prod_congr rfl fun j _ => VM.pick_eq _ _

theorem VM.below_eq {n : ℕ} (A : ℕ) (x : Fin n → F5) :
    (VM.below A x).toF = Bytecode.below A (fun i => (x i).toF) := by
  unfold VM.below Bytecode.below
  rw [sumL_range_toF]
  refine Finset.sum_congr rfl fun j _ => VM.eqAt_eq n x j

theorem VM.runGate_eq {n : ℕ} (rs : List (ℕ × ℕ)) (x : Fin n → F5) :
    (VM.runGate rs x).toF = Bytecode.runGate rs (fun i => (x i).toF) := by
  unfold VM.runGate Bytecode.runGate
  rw [list_sum_toF, List.map_map]
  congr 1; apply List.map_congr_left; intro p _; simp [Function.comp_apply, VM.below_eq]

theorem VM.result_eq (d : Description) (env : Env F5) :
    (VM.result d env).toF = Bytecode.result d (mapEnv env) := by
  unfold VM.result Bytecode.result
  have hrun := VM.run_eq d env
  have hcs : (VM.run d env).cs.map F5.toF = (Bytecode.run d (mapEnv env)).cs := by
    rw [← hrun]; rfl
  have hss : (VM.run d env).ss.map F5.toF = (Bytecode.run d (mapEnv env)).ss := by
    rw [← hrun]; rfl
  split_ifs
  · simp [VM.runGate_eq, VM.eqZeta_eq, VM.combine_eq, list_sum_toF, hcs, hss, mapEnv]
  · simp [VM.eqZeta_eq, VM.combine_eq, list_sum_toF, hcs, hss, mapEnv]

theorem termEnv_eq (pub : ℕ → F5) (bit : ℕ → Bool) (ξ : F5) (n : ℕ)
    (ch : ℕ → F5) (α : Fin n → F5) (cl : ℕ → ℕ → F5) :
    mapEnv (termEnv pub bit ξ n ch α cl) =
      Bytecode.termEnv (fun i => (pub i).toF) bit ξ.toF n (fun i => (ch i).toF)
        (fun i => (α i).toF) (fun i j => (cl i j).toF) := by
  unfold mapEnv termEnv Bytecode.termEnv
  congr 1; funext j; by_cases h : j < n <;> simp [h]

theorem evaluate_eq (d : Description) (pub : List Bytes) (claims alpha ch : List F5) :
    (evaluate d pub claims alpha ch).map F5.toF =
      Rust.evaluate d pub (claims.map F5.toF) (alpha.map F5.toF) (ch.map F5.toF) := by
  simp only [evaluate, Rust.evaluate, Option.bind_eq_bind]
  cases checkPublics d pub.flatten with
  | none => rfl
  | some _ =>
    simp only [Option.bind_some, List.length_map, guard_option_bind]
    split_ifs
    · simp only [pure, Option.map_some, Option.some.injEq]
      rw [VM.result_eq, termEnv_eq]
      have hxi : (⟨0, 1, 0, 0, 0⟩ : F5).toF = AdjoinRoot.root quintic := by
        simp [F5.toF, map_zero, map_one]; rfl
      have hch : (fun i => (ch.getD i 0).toF) = fun i => (ch.map F5.toF).getD i 0 := by
        funext i; exact (getD_map_toF ch i).symm
      have hal : (fun i : Fin d.shape.n => (alpha.getD i.val 0).toF) =
          fun i : Fin d.shape.n => (alpha.map F5.toF).getD i.val 0 := by
        funext i; exact (getD_map_toF alpha i.val).symm
      have hcl : (fun i j => (claims.getD (i * d.shape.nCols + j) 0).toF) =
          fun i j => (claims.map F5.toF).getD (i * d.shape.nCols + j) 0 := by
        funext i j; exact (getD_map_toF claims (i * d.shape.nCols + j)).symm
      have hpub : (fun i => (publicValue d pub.flatten i).toF) = Rust.publicValue d pub.flatten := by
        funext i; exact publicValue_eq d pub.flatten i
      rw [hxi, hch, hal, hcl, hpub]
    · rfl

/-! ## 7. Full semantic read, checked rows and verifier entrypoints -/

def toSemanticOut (o : SemanticOut) : Rust.SemanticOut :=
  ⟨o.alpha.map F5.toF, o.values.map F5.toF, o.challenges.map F5.toF, o.state⟩

private theorem readSemanticFrom_loop (l : Layout) (d : Description) (sem : Bytes) (hash : Hash) :
    ∀ (xs : List ℕ) (st : Digest) (pos : ℕ) (acc : F5) (draws : List F5),
      (forIn (m := Option) xs (st, pos, acc, draws) fun row p =>
        (readRow l d row sem p.2.1 hash p.1 p.2.2.1).bind fun res =>
          pure (ForInStep.yield (res.2.1, res.1, res.2.2.2, p.2.2.2 ++ [res.2.2.1]))).map
        (fun t => (t.1, t.2.1, t.2.2.1.toF, t.2.2.2.map F5.toF)) =
      forIn (m := Option) xs (st, pos, acc.toF, draws.map F5.toF) fun row p =>
        (Rust.readRow l d row sem p.2.1 hash p.1 p.2.2.1).bind fun res =>
          pure (ForInStep.yield (res.2.1, res.1, res.2.2.2, p.2.2.2 ++ [res.2.2.1]))
  | [], _, _, _, _ => rfl
  | r :: rs, st, pos, acc, draws => by
    simp only [List.forIn_cons, Option.bind_eq_bind]
    rw [← readRow_eq]
    cases readRow l d r sem pos hash st acc with
    | none => rfl
    | some res =>
      simp only [Option.map_some, Option.bind_some]
      change (forIn (m := Option) rs _ _).map _ = forIn (m := Option) rs _ _
      have h := readSemanticFrom_loop l d sem hash rs res.2.1 res.1 res.2.2.2 (draws ++ [res.2.2.1])
      simpa only [List.map_append, List.map_cons, List.map_nil] using h

theorem readSemanticFrom_eq (l : Layout) (d : Description)
    (start : Bytes → Hash → Option Digest) (pub : List Bytes) (sem : Bytes) (hash : Hash) :
    (readSemanticFrom l d start pub sem hash).map toSemanticOut =
      Rust.readSemanticFrom l d start pub sem hash := by
  unfold readSemanticFrom Rust.readSemanticFrom
  simp only [Option.bind_eq_bind, guard_option_bind]
  split_ifs
  · cases start (sem.take 32) hash with
    | none => rfl
    | some initial =>
      simp only [Option.bind_some]
      have hl := readSemanticFrom_loop l d sem hash (List.range l.claimsRow) initial 32 0 []
      simp only [toF_zero, List.map_nil] at hl
      rw [← hl]
      cases forIn (m := Option) (List.range l.claimsRow) (initial, 32, (0 : F5), ([] : List F5)) _ with
      | none => rfl
      | some st =>
        simp only [Option.map_some, Option.bind_some]
        cases parseRecord d l.claimsRow (sem.drop st.2.1) with
        | none => rfl
        | some payload =>
          simp only [Option.bind_some]
          rw [← decodeFSlice_eq]
          cases decodeFSlice payload ((d.shape.nOpen + 1) * l.cols) with
          | none => rfl
          | some values =>
            simp only [Option.map_some, Option.bind_some]
            rw [← List.map_take, ← List.map_drop, ← List.map_take, ← evaluate_eq]
            cases evaluate d pub (values.take (d.shape.nOpen * l.cols))
                (st.2.2.2.drop l.firstRound) (st.2.2.2.take l.firstRound) with
            | none => rfl
            | some c =>
              simp only [Option.map_some, Option.bind_some]
              have hchk : (st.2.2.1 = values.getD (d.shape.nOpen * l.cols + d.protocol.maskCol) 0 +
                  (st.2.2.2.take l.firstRound).getD (l.firstRound - 1) 0 * c) ↔
                  (st.2.2.1.toF = (values.map F5.toF).getD (d.shape.nOpen * l.cols + d.protocol.maskCol) 0 +
                  ((st.2.2.2.take l.firstRound).map F5.toF).getD (l.firstRound - 1) 0 * c.toF) := by
                rw [getD_map_toF, getD_map_toF, ← toF_mul, ← toF_add]
                exact F5.toF_injective.eq_iff.symm
              split_ifs with h h' h'
              · rfl
              · exact absurd (hchk.mp h) h'
              · exact absurd (hchk.mpr h') h
              · rfl
  · rfl

theorem readSemantic_eq (l : Layout) (d : Description) (airId : Digest) (pub : List Bytes)
    (sem : Bytes) (hash : Hash) :
    (readSemantic l d airId pub sem hash).map toSemanticOut =
      Rust.readSemantic l d airId pub sem hash :=
  readSemanticFrom_eq l d (seed d airId pub) pub sem hash

def toReceipt (r : Receipt) : Rust.Receipt :=
  ⟨r.first, r.second, r.folded, r.affine.map G10.toG, r.alpha.toG, r.beta.toG, r.final⟩

private theorem option_bind_congr {α β γ δ : Type}
    {o₁ : Option α} {o₂ : Option β} (m : α → β) (ho : o₁.map m = o₂)
    {k₁ : α → Option γ} {k₂ : β → Option δ} (g : γ → δ)
    (hk : ∀ a, (k₁ a).map g = k₂ (m a)) :
    (o₁ >>= k₁).map g = o₂ >>= k₂ := by
  rw [← ho]; cases o₁ with | none => rfl | some a => exact hk a

private theorem option_bind_same {α γ δ : Type}
    (o : Option α) {k₁ : α → Option γ} {k₂ : α → Option δ} (g : γ → δ)
    (hk : ∀ a, (k₁ a).map g = k₂ a) :
    (o >>= k₁).map g = o >>= k₂ := by
  cases o with | none => rfl | some a => exact hk a

private theorem option_guard_congr {γ δ : Type}
    {p q : Prop} [Decidable p] [Decidable q] (hpq : p ↔ q)
    {k₁ : Unit → Option γ} {k₂ : Unit → Option δ} (g : γ → δ)
    (hk : p → (k₁ ()).map g = k₂ ()) :
    (guard (f := Option) p >>= k₁).map g = guard (f := Option) q >>= k₂ := by
  rw [guard_option, guard_option]
  split_ifs with h1 h2 h2
  · exact hk h1
  · exact absurd (hpq.mp h1) h2
  · exact absurd (hpq.mpr h2) h1
  · rfl

theorem checkedRows_eq (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (table' : Rust.TableWeight)
    (htable : ∀ pw alpha fold kappa r eq digits,
      (table pw d alpha fold kappa r eq digits).toG =
        table' (toPointWeights pw) d (alpha.map F5.toF) (fold.1.toG, fold.2.toG)
          kappa.toF (r.map F5.toF) (eq.map F5.toF) (digits.map fun d k => (d k).toF))
    (l : Layout) (pub : List Bytes) (proof : Bytes) (hash : Hash) :
    (checkedRows d start table l pub proof hash).map (fun p => (p.1, toReceipt p.2)) =
      Rust.checkedRows d start table' l pub proof hash := by
  unfold checkedRows Rust.checkedRows
  set gmap : List ℕ × Receipt → List ℕ × Rust.Receipt := fun p => (p.1, toReceipt p.2)
  refine option_bind_congr toSemanticOut (readSemanticFrom_eq l d start pub _ hash) gmap fun out => ?_
  refine option_bind_congr (fun p => (p.1, p.2.map fun q => (q.1.toF, q.2.toF)))
    (sampleOOD_eq d out.state l.claimsRow _ hash) gmap fun sz => ?_
  refine option_bind_same _ gmap fun initial => ?_
  refine option_bind_congr (fun p => (p.1.map G10.toG, p.2))
    (sampleAffineG_eq hash initial 30 _ l.cols) gmap fun gs1 => ?_
  refine option_bind_congr (fun p => (p.1.toF, p.2))
    (scalarF_eq hash gs1.2 31 _) gmap fun ks2 => ?_
  refine option_bind_congr (fun p => (p.1.toG, p.2))
    (scalarG_eq hash ks2.2 32 _) gmap fun as3 => ?_
  refine option_bind_congr (fun p => (p.1.toG, p.2))
    (scalarG_eq hash as3.2 33 _) gmap fun bs4 => ?_
  refine option_bind_same _ gmap fun qss5 => ?_
  refine option_bind_congr (fun p => (p.1.toF, p.2))
    (scalarF_eq hash qss5.2 35 []) gmap fun ros => ?_
  rw [← checkedGeometry_eq]
  refine option_bind_same _ gmap fun geo => ?_
  dsimp only [toSemanticOut]
  have hproj := projected_eq (powersF ros.1 d.protocol.queries) geo
  rw [powersF_eq] at hproj
  have hm : ∀ k, (jointBaseGA d l (slice proof l.openings (l.slot 0 - l.openings))
      gs1.1 (projected (powersF ros.1 d.protocol.queries) geo).circle).getD k.val 0 =
      jointBaseG d l (slice proof l.openings (l.slot 0 - l.openings))
        gs1.1 (projected (powersF ros.1 d.protocol.queries) geo).circle k :=
    fun _ => rfl
  have hls := lineSumsAndCubicG_eq l (slice proof l.openings (l.slot 0 - l.openings))
    qss5.1 geo (powersF ros.1 d.protocol.queries)
    (projected (powersF ros.1 d.protocol.queries) geo).line
    (as3.1, bs4.1)
    (fun k => (jointBaseGA d l (slice proof l.openings (l.slot 0 - l.openings))
      gs1.1 (projected (powersF ros.1 d.protocol.queries) geo).circle).getD k.val 0)
  have hproj_c : (projected (powersF ros.1 d.protocol.queries) geo).circle.map F5.toF =
      (Rust.projected (Rust.powersF ros.1.toF d.protocol.queries) geo).circle :=
    congrArg Rust.Projected.circle hproj
  have hproj_l : ((projected (powersF ros.1 d.protocol.queries) geo).line.map fun q => (q.1.toF, q.2.toF)) =
      (Rust.projected (Rust.powersF ros.1.toF d.protocol.queries) geo).line :=
    congrArg Rust.Projected.line hproj
  simp only [hm, jointBaseG_eq, powersF_eq, hproj_c, hproj_l] at hls
  rcases hL : lineSumsAndCubicG l (slice proof l.openings (l.slot 0 - l.openings))
      qss5.1 geo (powersF ros.1 d.protocol.queries)
      (projected (powersF ros.1 d.protocol.queries) geo).line (as3.1, bs4.1)
      (fun k => (jointBaseGA d l (slice proof l.openings (l.slot 0 - l.openings))
        gs1.1 (projected (powersF ros.1 d.protocol.queries) geo).circle).getD k.val 0) with ⟨lhs₁, rhs₁, rhs₂⟩
  rcases hR : Rust.lineSumsAndCubicG l (slice proof l.openings (l.slot 0 - l.openings))
      qss5.1 geo (Rust.powersF ros.1.toF d.protocol.queries)
      (Rust.projected (Rust.powersF ros.1.toF d.protocol.queries) geo).line
      (as3.1.toG, bs4.1.toG)
      (Rust.jointBaseG d l (slice proof l.openings (l.slot 0 - l.openings))
        (gs1.1.map G10.toG)
        (Rust.projected (Rust.powersF ros.1.toF d.protocol.queries) geo).circle) with ⟨lhs₁', rhs₁', rhs₂'⟩
  have hls' : (lhs₁.toG, rhs₁.toG, rhs₂.toG) = (lhs₁', rhs₁', rhs₂') := by
    simp only [hm] at hL
    rw [hL, hR] at hls; exact hls
  have h1 : lhs₁.toG = lhs₁' := congrArg Prod.fst hls'
  have h2 : rhs₁.toG = rhs₁' := congrArg (Prod.fst ∘ Prod.snd) hls'
  have h3 : rhs₂.toG = rhs₂' := congrArg (Prod.snd ∘ Prod.snd) hls'
  dsimp only
  refine option_guard_congr (by rw [← h1, ← h2]; exact G10.toG_injective.eq_iff.symm) gmap fun _ => ?_
  have hclaim : (batchClaim d gs1.1 out.values
      (slice proof l.ood (l.inactive - l.ood))
      (readG (slice proof l.inactive 40) 0) ks2.1).toG =
      Rust.batchClaim d (gs1.1.map G10.toG) (out.values.map F5.toF)
        (slice proof l.ood (l.inactive - l.ood))
        (V2.Sound.RO.Exchange.Strict.Sequential.readG (slice proof l.inactive 40) 0)
        ks2.1.toF := by
    rw [batchClaim_eq, readG_eq]
  have hc0 : (finishRelationRoundG (slice proof l.round0 240) as3.1
      (batchClaim d gs1.1 out.values (slice proof l.ood (l.inactive - l.ood))
        (readG (slice proof l.inactive 40) 0) ks2.1)).toG =
      Rust.finishRelationRoundG (slice proof l.round0 240) as3.1.toG
        (Rust.batchClaim d (gs1.1.map G10.toG) (out.values.map F5.toF)
          (slice proof l.ood (l.inactive - l.ood))
          (V2.Sound.RO.Exchange.Strict.Sequential.readG (slice proof l.inactive 40) 0)
          ks2.1.toF) := by
    rw [finishRelationRoundG_eq, hclaim]
  have hc1 : (finishRelationRoundG (slice proof l.round1 240) bs4.1
      (finishRelationRoundG (slice proof l.round0 240) as3.1
        (batchClaim d gs1.1 out.values (slice proof l.ood (l.inactive - l.ood))
          (readG (slice proof l.inactive 40) 0) ks2.1))).toG =
      Rust.finishRelationRoundG (slice proof l.round1 240) bs4.1.toG
        (Rust.finishRelationRoundG (slice proof l.round0 240) as3.1.toG
          (Rust.batchClaim d (gs1.1.map G10.toG) (out.values.map F5.toF)
            (slice proof l.ood (l.inactive - l.ood))
            (V2.Sound.RO.Exchange.Strict.Sequential.readG (slice proof l.inactive 40) 0)
            ks2.1.toF)) := by
    rw [finishRelationRoundG_eq, hc0]
  have henc : encodeG (finishRelationRoundG (slice proof l.round1 240) bs4.1
        (finishRelationRoundG (slice proof l.round0 240) as3.1
          (batchClaim d gs1.1 out.values (slice proof l.ood (l.inactive - l.ood))
            (readG (slice proof l.inactive 40) 0) ks2.1))) ++ encodeG rhs₂ =
      Rust.encodeG (Rust.finishRelationRoundG (slice proof l.round1 240) bs4.1.toG
        (Rust.finishRelationRoundG (slice proof l.round0 240) as3.1.toG
          (Rust.batchClaim d (gs1.1.map G10.toG) (out.values.map F5.toF)
            (slice proof l.ood (l.inactive - l.ood))
            (V2.Sound.RO.Exchange.Strict.Sequential.readG (slice proof l.inactive 40) 0)
            ks2.1.toF))) ++ Rust.encodeG rhs₂' := by
    rw [encodeG_eq, encodeG_eq, hc1, h3]
  refine option_bind_congr (fun p => (p.1.toF, p.2))
    (by rw [← henc]; exact scalarF_eq hash ros.2 49 _) gmap fun ls6 => ?_
  have hstart : (finishRelationRoundG (slice proof l.round1 240) bs4.1
        (finishRelationRoundG (slice proof l.round0 240) as3.1
          (batchClaim d gs1.1 out.values (slice proof l.ood (l.inactive - l.ood))
            (readG (slice proof l.inactive 40) 0) ks2.1)) + rhs₂ * toG ls6.1).toG =
      Rust.finishRelationRoundG (slice proof l.round1 240) bs4.1.toG
        (Rust.finishRelationRoundG (slice proof l.round0 240) as3.1.toG
          (Rust.batchClaim d (gs1.1.map G10.toG) (out.values.map F5.toF)
            (slice proof l.ood (l.inactive - l.ood))
            (V2.Sound.RO.Exchange.Strict.Sequential.readG (slice proof l.inactive 40) 0)
            ks2.1.toF)) + rhs₂' * Rust.toG ls6.1.toF := by
    rw [toG_add, hc1, toG_mul, h3, toG_eq]
  refine option_bind_congr (fun t => (t.1.toG, t.2.1, t.2.2.map F5.toF))
    (by rw [← hstart]; exact finalRoundsG_eq hash ls6.2 _ _ (d.shape.n - 4)) gmap fun crr => ?_
  have heqt := equalityTables_eq crr.2.2
  rcases hEL : equalityTables crr.2.2 with ⟨eq, digits⟩
  rcases hER : Rust.equalityTables (crr.2.2.map F5.toF) with ⟨eq', digits'⟩
  have heqt' : (eq.map F5.toF, digits.map fun d k => (d k).toF) = (eq', digits') := by
    rw [hEL, hER] at heqt; exact heqt
  obtain ⟨heq1', heq2'⟩ := Prod.mk.inj heqt'
  dsimp only
  have hfinal :
      (finalMessageAtG (slice proof l.finalMsg (l.openings - l.finalMsg)) eq *
        (table (pointWeights d sz.2) d out.alpha (as3.1, bs4.1) ks2.1 crr.2.2 eq digits +
          toG (queryWeightMlePairs geo crr.2.2 digits
            (powersF ros.1 d.protocol.queries) * ls6.1))).toG =
      Rust.finalMessageAtG (slice proof l.finalMsg (l.openings - l.finalMsg)) eq' *
        (table' (Rust.pointWeights d (sz.2.map fun q => (q.1.toF, q.2.toF)))
          d (out.alpha.map F5.toF) (as3.1.toG, bs4.1.toG) ks2.1.toF
          (crr.2.2.map F5.toF) eq' digits' +
          Rust.toG (Rust.queryWeightMlePairs geo (crr.2.2.map F5.toF) digits'
            (Rust.powersF ros.1.toF d.protocol.queries) * ls6.1.toF)) := by
    rw [toG_mul, finalMessageAtG_eq, heq1', toG_add, htable,
      pointWeights_eq, heq1', heq2', toG_eq, toF_mul,
      queryWeightMlePairs_eq, heq2', powersF_eq]
  refine option_guard_congr (by rw [← hfinal]; exact G10.toG_injective.eq_iff.symm) gmap fun _ => rfl

theorem verifyWith_eq (d : Description) (start : Bytes → Hash → Option Digest)
    (table : TableWeight) (table' : Rust.TableWeight)
    (htable : ∀ pw alpha fold kappa r eq digits,
      (table pw d alpha fold kappa r eq digits).toG =
        table' (toPointWeights pw) d (alpha.map F5.toF) (fold.1.toG, fold.2.toG)
          kappa.toF (r.map F5.toF) (eq.map F5.toF) (digits.map fun d k => (d k).toF))
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (hash : Hash) :
    (verifyWith d start table magic pub proof hash).map toReceipt =
      Rust.verifyWith d start table' magic pub proof hash := by
  unfold verifyWith Rust.verifyWith
  simp only [Option.bind_eq_bind]
  cases layout d with
  | none => rfl
  | some l =>
    simp only [Option.bind_some]
    cases parseAndScan d magic l proof with
    | none => rfl
    | some _ =>
      simp only [Option.bind_some]
      rw [← checkedRows_eq d start table table' htable]
      cases checkedRows d start table l pub proof hash with
      | none => rfl
      | some qr =>
        simp only [Option.map_some, Option.bind_some, toReceipt]
        cases mergedMerkle d l proof qr.1 (qr.2.first, qr.2.second) qr.2.folded hash <;> rfl

theorem verifyReport_eq (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) :
    (verifyReport d airId magic pub proof hash).map toReceipt =
      Rust.verifyReport d airId magic pub proof hash :=
  verifyWith_eq d (seed d airId pub) atTableG Rust.atTableG
    (fun pw alpha fold kappa r eq digits => atTableG_eq pw d alpha fold kappa r eq digits)
    magic pub proof hash

theorem verifyInner_eq (d : Description) (airId : Digest) (magic : Bytes) (pub : List Bytes)
    (proof : Bytes) (hash : Hash) :
    verifyInner d airId magic pub proof hash =
      Rust.verifyInner d airId magic pub proof hash := by
  unfold verifyInner Rust.verifyInner
  rw [← verifyReport_eq]
  cases verifyReport d airId magic pub proof hash <;> rfl

theorem modeReport_eq (d : Description) (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (t : Trace) :
    (modeReport d fmt suffix magic pub proof (fun x => t.lookup x)).map toReceipt =
      Rust.modeReport d fmt suffix magic pub proof t :=
  verifyWith_eq d (startFor d fmt pub) (tableFor d suffix) (Rust.tableFor d suffix)
    (fun pw alpha fold kappa r eq digits => tableFor_eq d suffix pw alpha fold kappa r eq digits)
    magic pub proof (fun x => t.lookup x)

theorem modeInner_eq (d : Description) (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (t : Trace) :
    modeInner d fmt suffix magic pub proof (fun x => t.lookup x) =
      (Rust.modeReport d fmt suffix magic pub proof t).map fun _ => () := by
  unfold modeInner
  rw [← modeReport_eq]
  cases modeReport d fmt suffix magic pub proof (fun x => t.lookup x) <;> rfl

end StarkGen.FiatShamir.Discharge.Executable
