import StarkGen.Bytecode.PaymentV2

namespace StarkGen.Bytecode.Payment

/-- A partition by a function of the key preserves each fibre. -/
theorem fibre {α : Type} (xs : List Entry) (k : Entry → α) (p : α → Bool)
    (a : Entry) (h : p (k a) = true) (f : Entry → Bool)
    (hf : ∀ e, f e = true → k e = k a) :
    (xs.filter (fun e => p (k e))).filter f = xs.filter f := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  cases he : f e with
  | false => simp
  | true => simp [hf _ he,h]

def paired (xs : List Entry) (e : Entry) : Bool :=
  let same := xs.filter fun f => f.tagDelta = e.tagDelta
  (same.filter fun f => f.side < table.nP).length == 1 &&
  (same.filter fun f => ¬ f.side < table.nP).length == 1 &&
  same.all fun f => f.cond == e.cond && f.condPub == e.condPub

structure Pairs (xs : List Entry) : Prop where
  ok : xs.all (paired xs) = true

theorem tagSplit (xs : List Entry) (n : ℕ) {l r : List Entry}
    (hl : xs.filter (fun e => decide (e.tagDelta < n)) = l)
    (hr : xs.filter (fun e => !decide (e.tagDelta < n)) = r)
    (a : Pairs l) (b : Pairs r) : Pairs xs := by
  constructor
  apply List.all_eq_true.mpr
  intro e he
  have take (p : ℕ → Bool) (h : p e.tagDelta = true)
      (c : Pairs (xs.filter fun i => p i.tagDelta)) : paired xs e = true := by
    have v := List.all_eq_true.mp c.ok e (List.mem_filter.mpr ⟨he,h⟩)
    unfold paired at v
    rw [fibre xs Entry.tagDelta p e h _ (fun _ hk => of_decide_eq_true hk)] at v
    exact v
  subst l r
  cases h : decide (e.tagDelta < n) with
  | true => exact take (fun k => decide (k < n)) h a
  | false => exact take (fun k => !decide (k < n)) (by simp [h]) b

def groupBound (e : Entry) : Bool :=
  (table.entries.filter fun f => f.side = e.side ∧ f.lo = e.lo).length ≤ 256

set_option maxRecDepth 4096 in
theorem groupBound_all : table.entries.all groupBound = true := by
  apply List.all_eq_true.mpr
  intro e _
  let g : Entry → Bool := fun f => decide (f.side = e.side ∧ f.lo = e.lo)
  have take (p : ℕ → Bool) (h : p e.side = true)
      (c : (table.entries.filter (fun i => p i.side)).length ≤ 256) :
      (table.entries.filter g).length ≤ 256 := by
    rw [← fibre table.entries Entry.side p e h g (fun _ hk => (of_decide_eq_true hk).1)]
    exact List.filter_sublist.length_le.trans c
  apply decide_eq_true
  cases h : decide (e.side < 2) with
  | true => exact take (fun k => decide (k < 2)) h (of_decide_eq_true (Eq.refl true))
  | false => exact take (fun k => !decide (k < 2)) (by simp only [h,Bool.not_false]) (of_decide_eq_true (Eq.refl true))

#print axioms tagSplit
#print axioms groupBound_all
end StarkGen.Bytecode.Payment
