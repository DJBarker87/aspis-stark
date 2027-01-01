import StarkGen.Bytecode.Inputs
import StarkGen.Bytecode.PosDegree
import StarkGen.Bytecode.LogDegree

noncomputable section
namespace StarkGen.Bytecode
open Finset

theorem index_block {a n r g : ℕ} (h : (blockList a n).findIdx? (· == r) = some g) :
    g < n ∧ r = a + g := by
  obtain ⟨hg, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp [blockList] at hg he
  exact ⟨hg, he.symm⟩

variable {E : Type} [Field E] {d : Description}

def RegBound (j : ℕ) (w : Walk) (s : E → State E) :=
  ∀ r, Bd j (w.deg r) (fun t => (s t).regs r)

theorem RegBound.block {j w} {s : E → State E} (h : RegBound j w s)
    (a n i : ℕ) (hi : i < n) : Bd j (blockDeg w a n) (fun t => (s t).regs (a+i)) :=
  (h _).mono (le_dmaxL (List.mem_map.mpr ⟨_, mem_blockList.mpr ⟨by omega, by omega⟩, rfl⟩) _)

theorem RegBound.pack {j w} {s : E → State E} (h : RegBound j w s) (ξ : E) (a b c e : ℕ) :
    Bd j (dmaxL [w.deg a, w.deg b, w.deg c, w.deg e])
      (fun t => pack4 ξ ((s t).regs a) ((s t).regs b) ((s t).regs c) ((s t).regs e)) := by
  apply Bd.pack <;> apply (h _).mono <;> apply le_dmaxL <;> simp

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (ch : ℕ → E)
    (i : Fin d.shape.n) (cl : E → ℕ → ℕ → E) (α : E → ℕ → E)

/-- Only claims and coordinates vary along a slice. -/
def varying (t : E) : Env E := ⟨ξ, pub, bit, cl t, α t, ch⟩

set_option maxHeartbeats 560000 in
theorem instruction_degree (hv : validOk d = true)
    (hc : ∀ o k, Bd i.val (openingDeg d.shape.n (d.openingAt o)) (fun t => cl t o k))
    (ha : ∀ f l k, Slice (if f ≤ i.val ∧ i.val < f + l then 1 else 0)
      (fun t => selprodAt (α t) f l k))
    (w : Walk) (s : E → State E) (h : RegBound i.val w s)
    (ins : Instr) (ho : operandOk d ins = true) (a g : ℕ)
    (hi : (writes ins).findIdx? (· == a) = some g) :
    Bd i.val (outDeg d w ins g)
      (fun t => (step d (varying pub bit ξ ch cl α t) (s t) ins).regs a) := by
  let env := varying pub bit ξ ch cl α
  have hsref (q : SRef) (t : E) : sref (env t) q = sref (env 0) q := by cases q <;> rfl
  have hgate (t : E) : gateOpen (env t) = gateOpen (env 0) := by funext q; cases q <;> rfl
  have hbref (q : BRef) (t : E) : bref d (env t) q = bref d (env 0) q := by
    funext k; cases q <;> rfl
  have single {x : ℕ} (h : [x].findIdx? (· == a) = some g) : a = x := by
    obtain ⟨hg, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp at hg
    subst g; simpa using (beq_iff_eq.mp he).symm
  cases ins <;> simp only [writes] at hi
  case add =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).add (h _)
  case sub =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).sub (h _)
  case mul =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).mul (h _)
  case sqr =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).pow 2
  case mulc =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).scale _
  case addc =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).plus (Bd.const _)
  case fma =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact ((h _).mul (h _)).add (h _)
  case sqsub dst u =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    refine ((h u).pow 2).minus ?_
    intro hn
    simp only [dscale] at hn ⊢
    exact (h u (by omega)).mono (by omega)
  case pack4 =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact h.pack ξ _ _ _ _
  case pma =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).add ((h _).mul (h.pack ξ _ _ _ _))
  case sum =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    exact Bd.list fun k hk => (h k).mono (le_dmaxL (List.mem_map.mpr ⟨k,hk,rfl⟩) _)
  case lanes dst ts =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    refine Bd.list fun q hq => ?_
    have hg : ∀ t, gateOpen (varying pub bit ξ ch cl α t) q.2.2 = gateOpen (env 0) q.2.2 :=
      fun t => congrFun (hgate t) _
    simp only [hg, show ∀ t, sref (varying pub bit ξ ch cl α t) q.2.1 = sref (env 0) q.2.1 from hsref q.2.1]
    split
    · exact ((h q.1).mono (le_dmaxL (l := ts.map fun q => w.deg q.1)
        (List.mem_map.mpr ⟨q,hq,rfl⟩) _)).scale _
    · exact Bd.const _
  case linc dst ts =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    refine Bd.list fun q hq => ?_
    simp only [show ∀ t, sref (varying pub bit ξ ch cl α t) q.2 = sref (env 0) q.2 from hsref q.2]
    exact ((h q.1).mono (le_dmaxL (l := ts.map fun q => w.deg q.1) (List.mem_map.mpr ⟨q,hq,rfl⟩) _)).scale _
  case ldcol =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact hc _ _
  case ldpub =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact Bd.const (pub _)
  case ldch =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact Bd.const (ch _)
  case ldk =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact Bd.const _
  case mulp =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]
    exact (h _).times (pub _)
  case sel dst p u v =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    cases he : bit p <;> simp only [varying, he, Bool.false_eq_true, ite_false, ite_true]
    · exact (h v).right _
    · exact (h u).left _
  case emit => cases hi
  case emitsum => cases hi
  case rowsel dst k =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    intro _
    have hs := ha 0 d.shape.n k
    simpa only [selprodAt, Nat.zero_add, Nat.zero_le, true_and, varying, eqRow] using hs
  case selsum dst set u v =>
    rw [single hi]; simp only [step, State.set, Function.update_self, outDeg]

    have hset : set < d.rowSets.length := by simpa [operandOk] using ho
    have hg := valid_rowSets hv (d.rowSets.getD set default)
      (by rw [List.getD_eq_getElem _ _ hset]; exact List.getElem_mem hset)
    simp only [rowSetOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hgs⟩, _⟩, _⟩ := hg
    refine Bd.list fun k hk => ?_
    obtain ⟨⟨⟨⟨⟨_, _⟩, hlo⟩, _⟩, _⟩, hhi⟩ := hgs k hk
    exact (Bd.list (v := fun t l => (s t).regs (u+l)) fun l hl => h.block u _ l (hhi l hl)).mul
      (Bd.list (v := fun t l => (s t).regs (v+l)) fun l hl => h.block v _ l (hlo l hl))
  all_goals obtain ⟨hg, he⟩ := index_block hi; subst a
  all_goals simp only [step, outDeg, State.setBlock, Nat.le_add_right, Nat.add_lt_add_iff_left, hg, and_self,
    ite_true, Nat.add_sub_cancel_left]
  case ldcols => exact hc _ _
  case ldchs => exact Bd.const (ch _)
  case selprod => exact fun _ => ha _ _ _
  case dots dst k flag ts =>
    simp only [show ∀ t, gateOpen (varying pub bit ξ ch cl α t) = gateOpen (env 0) from hgate]
    split
    · refine Bd.list fun q hq => ?_
      simp only [show ∀ t, bref d (varying pub bit ξ ch cl α t) q.br = bref d (env 0) q.br from hbref q.br]
      exact ((h q.src).mono (le_dmaxL (l := ts.map fun q => w.deg q.src) (List.mem_map.mpr ⟨q,List.mem_of_mem_filter hq,rfl⟩) _)).times _
    · exact Bd.list fun q hq =>
        (h q.src).mono (le_dmaxL (l := ts.map fun q => w.deg q.src) (List.mem_map.mpr ⟨q,List.mem_of_mem_filter hq,rfl⟩) _)
  case pos2 dst z succ x u blk loc rate =>
    simp only [operandOk, Bool.and_eq_true] at ho
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ho.1
    simp only [hp, Nat.le_add_right, Nat.add_lt_add_iff_left, hg, and_self,
      ite_true, Nat.add_sub_cancel_left, dite_true]
    refine pos2_degree p ξ (fun t k => (s t).regs (z+k.val)) (fun t k => (s t).regs (succ+k.val))
      (fun t k => (s t).regs (x+k.val)) (fun t k => (s t).regs (u+k.val)) (fun t => (s t).regs blk)
      (fun t k => (s t).regs (loc+k.val)) rate _ _ _ _ _ _ _ (fun k => h.block _ _ _ k.isLt)
      (h z) ?_ (fun k => h.block _ _ _ k.isLt) (fun _ => h _) (h blk) (fun _ => h _) ⟨g,hg⟩
    intro k hk
    simp only [show rate ≠ 0 by omega, ite_false]
    exact h.block _ _ _ hk
  case logup dst tbl z high low act reps =>
    simp only [operandOk, Bool.and_eq_true, decide_eq_true_eq] at ho
    have ht : tbl < d.tables.length := ho.1.1
    have ht' := valid_tables hv (d.table tbl)
      (by unfold Description.table; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
    let q := reps.getD g default
    have hq : q ∈ reps := by unfold q; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
    refine logup_degree ht' env (fun _ => rfl) (fun t k => (s t).regs (z+k))
      (fun t k => (s t).regs (high+k)) (fun t k => (s t).regs (low+k))
      (fun t => (s t).regs act) (fun t => (s t).regs q.lam) (fun t => (s t).regs q.chi)
      (fun t => (s t).regs q.h) _ (blockDeg w high _) (blockDeg w low _) _ _ _
      (h.block _ _) (h.block _ _) (h.block _ _) (h act) ?_ ?_ ?_
    · exact (h _).mono (le_dmaxL (List.mem_flatMap.mpr ⟨q,hq,by simp⟩) _)
    · exact (h _).mono (le_dmaxL (List.mem_flatMap.mpr ⟨q,hq,by simp⟩) _)
    · exact (h _).mono (le_dmaxL (l := reps.map fun q => w.deg q.h) (List.mem_map.mpr ⟨q,hq,rfl⟩) _)

#print axioms instruction_degree
end StarkGen.Bytecode
