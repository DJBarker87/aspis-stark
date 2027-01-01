import StarkGen.Bytecode.Instruction

open Finset
noncomputable section
namespace StarkGen.Bytecode
variable {E : Type} [Field E] {d : Description}

theorem combine_append (θ : E) (l : List E) (a : E) :
    combine θ (l ++ [a]) = combine θ l + θ ^ l.length * a := by
  induction l with
  | nil => simp [combine]
  | cons x xs ih =>
    simp only [List.cons_append, combine, ih, List.length_cons, pow_succ]
    ring

theorem ss_step (d : Description) (env : Env E) (s : State E) (ins : Instr) :
    (step d env s ins).ss = match ins with
      | .emitsum a => s.ss ++ [s.regs a]
      | _ => s.ss := by
  cases ins <;> simp only [step, State.set, State.setBlock] <;> (try split) <;> rfl

theorem reg_step (d : Description) (w : Walk) (ins : Instr) (a : ℕ) :
    (walkStep d w ins).deg a =
      match (writes ins).findIdx? (· == a) with
      | some g => outDeg d w ins g
      | none => w.deg a := by
  cases ins <;> rfl

structure ProgramBound (j : ℕ) (θ : E) (w : Walk) (s : E → State E) : Prop where
  regs : RegBound j w s
  len : ∀ t, (s t).cs.length = w.nEmit
  cs : Bd j w.cdeg (fun t => combine θ (s t).cs)
  ss : Bd j w.sdeg (fun t => (s t).ss.sum)

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (ch : ℕ → E)
    (i : Fin d.shape.n) (cl : E → ℕ → ℕ → E) (α : E → ℕ → E)
    (hv : validOk d = true)
    (hc : ∀ o k, Bd i.val (openingDeg d.shape.n (d.openingAt o)) (fun t => cl t o k))
    (ha : ∀ f l k, Slice (if f ≤ i.val ∧ i.val < f + l then 1 else 0)
      (fun t => selprodAt (α t) f l k))

include hv hc ha in
theorem program_step (θ : E) (w : Walk) (s : E → State E) (h : ProgramBound i.val θ w s)
    (ins : Instr) (ho : operandOk d ins = true) :
    ProgramBound i.val θ (walkStep d w ins)
      (fun t => step d (varying pub bit ξ ch cl α t) (s t) ins) := by
  constructor
  · intro a
    rw [reg_step]
    cases hi : (writes ins).findIdx? (· == a) with
    | some g => exact instruction_degree pub bit ξ ch i cl α hv hc ha w s h.regs ins ho a g hi
    | none =>
      have hn : a ∉ writes ins := by
        intro he
        simpa using List.findIdx?_eq_none_iff.mp hi a he
      simp only [step_frame _ _ _ _ _ hn]
      exact h.regs a
  · intro t
    rw [cs_step]
    cases ins <;> simp only [List.length_append, List.length_cons, List.length_nil, h.len] <;> rfl
  · simp only [cs_step]
    cases ins with
    | emit a =>
      simp only [combine_append, h.len]
      exact (h.cs.left _).plus (((h.regs a).scale (θ ^ w.nEmit)).right _)
    | _ => exact h.cs
  · simp only [ss_step]
    cases ins with
    | emitsum a =>
      simp only [List.sum_append, List.sum_singleton]
      exact (h.ss.left _).plus ((h.regs a).right _)
    | _ => exact h.ss

include hv hc ha in
theorem program_degree (θ : E) :
    ProgramBound i.val θ (walk d) (fun t => run d (varying pub bit ξ ch cl α t)) := by
  suffices ∀ l : List Instr, (∀ ins ∈ l, operandOk d ins = true) →
      ∀ w s, ProgramBound i.val θ w s →
      ProgramBound i.val θ (l.foldl (walkStep d) w)
        (fun t => l.foldl (step d (varying pub bit ξ ch cl α t)) (s t)) from
    this d.code (valid_operand hv) Walk.init (fun _ => State.init)
      ⟨fun _ => Bd.const _, fun _ => rfl, Bd.const _, Bd.const _⟩
  intro l
  induction l with
  | nil => exact fun _ _ _ h => h
  | cons ins l ih =>
    intro hl w s hw
    exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) _ _
      (program_step pub bit ξ ch i cl α hv hc ha θ w s hw ins (hl _ List.mem_cons_self))

theorem eqZeta_degree (r : Fin d.shape.n → E) :
    Slice 1 (fun t => eqZeta d (termEnv pub bit ξ d.shape.n ch (Function.update r i t) (cl t))) := by
  refine Slice.prod _ (fun j : ℕ => if i.val = j then 1 else 0) ?_ (by simp [i.isLt])
  intro j
  have hj : Slice (if i.val = j then 1 else 0)
      (fun t => (termEnv pub bit ξ d.shape.n ch (Function.update r i t) (cl t)).alpha j) := by
    by_cases hj : j < d.shape.n
    · simpa only [termEnv, hj, dite_true, Fin.ext_iff] using point_degree r i ⟨j,hj⟩
    · simp only [termEnv, hj, dite_false]; exact Slice.const _
  exact ((Slice.const (1 - ch (d.protocol.zc+j))).sub hj).add
    ((Slice.const (n := 0) (2 * ch (d.protocol.zc+j))).mul hj |>.mono (by simp))

theorem degree_le (hv : validOk d = true) (i : Fin d.shape.n) :
    max ((walk d).cdeg i.val + 1) ((walk d).sdeg i.val) + gateDegree d i.val ≤
      d.protocol.sumcheckDegree := by
  have hd : degreeBound d ≤ d.protocol.sumcheckDegree := by
    simp only [validOk, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1.2
  let v := fun j => max ((walk d).cdeg j + 1) ((walk d).sdeg j) + gateDegree d j
  have hm : ∀ (l : List ℕ) (b : ℕ), v i.val ∈ l ∨ v i.val ≤ b → v i.val ≤ l.foldl max b := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro b h
      simp only [List.mem_cons] at h
      apply ih
      rcases h with (h | h) | h
      · exact Or.inr (h ▸ le_max_right _ _)
      · exact Or.inl h
      · exact Or.inr (h.trans (le_max_left _ _))
  exact ((hm ((List.range d.shape.n).map v) 0
    (Or.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr i.isLt,rfl⟩))).trans hd)

include hv in
theorem result_degree (h11 : s11 d = true) (tr : IOP.Trace (cfgOf d) E)
    (r : Fin d.shape.n → E) :
    Slice d.protocol.sumcheckDegree (fun t => result d (inputs pub bit ξ ch tr r i t)) := by
  let c := fun t => claimsOf d tr (Function.update r i t)
  let a := fun t j => if h : j < d.shape.n then Function.update r i t ⟨j,h⟩ else 0
  have h := program_degree pub bit ξ ch i c a hv (claim_degree tr r i) (selector_degree r i)
    (ch d.protocol.thetaIndex)
  simp only [s11, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h11
  obtain ⟨h1,h2⟩ := h11 i.val i.isLt
  let m := max ((walk d).cdeg i.val + 1) ((walk d).sdeg i.val)
  have raw : Slice m (fun t =>
      eqZeta d (inputs pub bit ξ ch tr r i t) *
        combine (ch d.protocol.thetaIndex) (run d (inputs pub bit ξ ch tr r i t)).cs +
        (run d (inputs pub bit ξ ch tr r i t)).ss.sum) :=
    (((eqZeta_degree pub bit ξ ch i c r).mul (h.cs h1)).mono
      (by rw [Nat.add_comm]; exact le_max_left _ _)).add ((h.ss h2).mono (le_max_right _ _))
  have hd := degree_le hv i
  unfold result gated
  by_cases b : d.masked = true
  · simp only [b,ite_true]
    have hn : 0 < d.shape.n := Nat.zero_lt_of_lt i.isLt
    let k : Fin d.shape.n := ⟨0,hn⟩
    have hg : Slice (gateDegree d i.val)
        (fun t => 1 - (inputs pub bit ξ ch tr r i t).alpha 0) := by
      simp only [gateDegree,b,true_and,inputs,termEnv,hn,dite_true]
      apply (Slice.const _).sub
      simpa only [Fin.ext_iff,k] using point_degree r i k
    exact (hg.mul raw).mono (by rw [Nat.add_comm]; exact hd)
  · simp only [b,ite_false]
    exact raw.mono ((Nat.le_add_right _ _).trans hd)

#print axioms program_degree
#print axioms result_degree
end StarkGen.Bytecode
