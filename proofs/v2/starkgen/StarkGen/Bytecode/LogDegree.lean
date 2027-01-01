import StarkGen.Bytecode.Degree

open Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {j : ℕ}

/-- The product in each summand omits one factor. -/
theorem cofactor_degree (s : Finset ℕ) (v w : E → ℕ → E) (a b : Deg)
    (hv : ∀ i, Bd j a (fun t => v t i)) (hw : ∀ i, Bd j b (fun t => w t i)) :
    Bd j (dadd b (dscale a (s.card - 1)))
      (fun t => ∑ i ∈ s, w t i * ∏ k ∈ s.erase i, v t k) := by
  refine Bd.sum fun i hi => ?_
  have h := Bd.prod (s := s.erase i) (v := v) (j := j) (a := a) fun k _ => hv k
  rw [card_erase_of_mem hi] at h
  exact (hw i).mul h

theorem logup_degree {d : Description} {tb : Table} (ht : tableOk d tb = true)
    (env : E → Env E) (hf : ∀ t, (env t).bit = (env 0).bit)
    (z hi lo : E → ℕ → E) (act lam chi h : E → E) (zd hd ld ad hm ch : Deg)
    (hz : ∀ i < tb.nLanes, Bd j zd (fun t => z t i))
    (hh : ∀ i < 2 ^ (d.shape.n - tb.nl), Bd j hd (fun t => hi t i))
    (hl : ∀ i < 2 ^ tb.nl, Bd j ld (fun t => lo t i))
    (ha : Bd j ad act) (hla : Bd j ch lam) (hc : Bd j ch chi) (hhm : Bd j hm h) :
    Bd j (logupDeg tb zd (dadd hd ld) ad hm ch)
      (fun t => logupOut tb (env t) (z t) (hi t) (lo t) (act t) (lam t) (chi t) (h t)) := by
  let rho := dadd hd ld
  let vd := dadd rho (dmax (dadd (dscale ch 64) zd) dzero)
  let dd := dmax vd ch
  let v := fun t => sideV tb (entryVal tb (z t) (hi t) (lo t) (lam t))
  let w := fun t => sideV tb fun e => hi t e.block * lo t e.lo * condVal (env t) e
  let δ := fun t i => chi t - v t i
  have key (e : Entry) (he : e ∈ tb.entries) :
      Bd j rho (fun t => hi t e.block * lo t e.lo) ∧ e.window < tb.windows.length := by
    have hh' := table_entries ht e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at hh'
    exact ⟨(hh _ hh'.1.1.1.1.1.2).mul (hl _ hh'.1.1.1.1.2), hh'.1.2⟩
  have hw (i : ℕ) : Bd j rho (fun t => w t i) := by
    refine Bd.list fun e he => ?_
    have hcnd : ∀ t, condVal (env t) e = condVal (env 0) e := by
      intro t; unfold condVal; rw [hf t]
    simp only [hcnd]
    exact (key e (List.mem_of_mem_filter he)).1.times _
  have hv (i : ℕ) : Bd j vd (fun t => v t i) := by
    refine Bd.list fun e he => ?_
    obtain ⟨hr, hwin⟩ := key e (List.mem_of_mem_filter he)
    have bound := span_le (table_windows ht) e.window hwin
    have cap : (tb.span e.window).2 ≤ 64 := by
      have h1 := table_windows ht
      simp only [windowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact (h1 _ hwin).2
    have hval : Bd j (dadd (dscale ch 64) zd) (fun t => windowValue tb (z t) e.window (lam t)) := by
      refine Bd.sum fun k hk => ?_
      have hk' := mem_range.mp hk
      have hp : Bd j (dscale ch 64) (fun t => lam t ^ (k+1)) :=
        (hla.pow _).mono (min_le_min_left _ (Nat.mul_le_mul_left _ (by omega)))
      exact hp.mul (hz _ (by omega))
    exact hr.mul ((Bd.const _).plus (hval.left dzero))
  have hδ (i : ℕ) : Bd j dd (fun t => δ t i) := (hc.right vd).minus ((hv i).left ch)
  let ps := range tb.nP
  let cs := Ico tb.nP (tb.nP + tb.nC)
  have dp := Bd.prod (s := ps) (v := δ) (j := j) (a := dd) fun k _ => hδ k
  have dc := Bd.prod (s := cs) (v := δ) (j := j) (a := dd) fun k _ => hδ k
  have np := cofactor_degree ps δ w dd rho hδ hw
  have nc := cofactor_degree cs δ w dd rho hδ hw
  rw [show ps.card = tb.nP from card_range _] at dp np
  rw [show cs.card = tb.nC by simp [cs]] at dc nc
  have inner := (dp.mul ((hhm.mul dc).add nc)).sub (dc.mul np)
  have res := ha.mul ((dp.mul dc).mul inner)
  simpa only [logupOut, logupFinal, w, mul_assoc] using! res

#print axioms logup_degree
end StarkGen.Bytecode
