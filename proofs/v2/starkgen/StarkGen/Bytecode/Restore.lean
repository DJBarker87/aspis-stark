import StarkGen.Bytecode.WalkCertificate
import StarkGen.Bytecode.Selectors

/-! The packed arithmetic writes registers 167 and above. Read the column and
selector blocks from the snapshot immediately before the packed arithmetic. -/
namespace StarkGen.Bytecode.Cert

def high (i : Instr) := (writes i).all fun r => 167 ≤ r

def Low (s t : State) := ∀ r : ℕ, r < 167 →
  t.w.defd r = s.w.defd r ∧ t.w.deg r = s.w.deg r ∧
    t.p.prov r = s.p.prov r ∧ t.t.tag r = s.t.tag r

private theorem frame (d : Description) (s : State) (i : Instr) (h : high i = true) :
    Low s (next d s i) := by
  intro r hr
  have no : r ∉ writes i := fun e => Nat.not_le_of_lt hr
    (of_decide_eq_true (List.all_eq_true.mp h _ e))
  have miss : (writes i).findIdx? (· == r) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro a ha
    simp only [beq_eq_false_iff_ne]
    exact fun e => no (e ▸ ha)
  refine ⟨?_,?_,?_,tag_frame d s.t i r no⟩
  · have he : (walkStep d s.w i).defd r = (s.w.defd r || (writes i).contains r) := by
      cases i <;> rfl
    have hc : (writes i).contains r = false := by simp [no]
    simp only [next,he,hc,Bool.or_false]
  · simp only [next,reg_step,miss]
  · cases i <;> simp only [next,scopeStep,setProv,writes] at miss ⊢ <;>
      (try simp only [miss])
    split <;> rfl

def restore (s t : State) : State :=
  ⟨{t.w with
     defd := fun r => if r < 167 then s.w.defd r else t.w.defd r
     deg := fun r => if r < 167 then s.w.deg r else t.w.deg r},
   {t.p with prov := fun r => if r < 167 then s.p.prov r else t.p.prov r},
   {t.t with tag := fun r => if r < 167 then s.t.tag r else t.t.tag r}⟩

theorem restored {d : Description} {s t : State} {xs : List Instr}
    (h : Covers d s xs t) (ok : xs.all high = true) : Covers d s xs (restore s t) := by
  have same : Low s t := by
    unfold Covers at h
    subst t
    induction xs generalizing s with
    | nil => exact fun _ _ => ⟨rfl,rfl,rfl,rfl⟩
    | cons i xs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at ok
      intro r hr
      obtain ⟨a,b,c,e⟩ := frame d s i ok.1 r hr
      obtain ⟨f,g,k,l⟩ := ih (s := next d s i) ok.2 r hr
      exact ⟨f.trans a,g.trans b,k.trans c,l.trans e⟩
  have eq {α : Type} (f g : ℕ → α) (hg : ∀ r, r < 167 → g r = f r) :
      (fun r => if r < 167 then f r else g r) = g := by
    funext r
    split
    · exact (hg _ ‹_›).symm
    · rfl
  unfold restore
  rw [eq _ _ (fun r hr => (same r hr).1),eq _ _ (fun r hr => (same r hr).2.1),
      eq _ _ (fun r hr => (same r hr).2.2.1),eq _ _ (fun r hr => (same r hr).2.2.2)]
  exact h


#print axioms restored
end StarkGen.Bytecode.Cert
