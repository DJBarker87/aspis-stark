import Init

/-! A necessary condition for assigning calls to the slots of a causal
program. The arguments use the types of Program.input and Program.causal
with an arbitrary answer type and address type. -/
namespace StarkGen.Zk.Prefix.Seeded.Order

variable {m n : Nat} {W K : Type}
    (issue : Fin m → (Fin m → W) → Option K)
    (causal : ∀ i x y, (∀ j, j < i → x j = y j) → issue i x = issue i y)
    (x y : Fin m → W)

include causal

/-- If a single oracle answer changes, every earlier call stays identical.
Slots without a request use the same supplied word in both runs. -/
theorem same_until (cut : Nat) (address : K)
    (answer : ∀ i, issue i x = issue i y → issue i x ≠ some address → x i = y i)
    (early : ∀ i : Fin m, i.val < cut → issue i x ≠ some address) :
    ∀ i : Fin m, i.val ≤ cut → issue i x = issue i y := by
  have same (t : Nat) (ht : t ≤ cut) : ∀ i : Fin m, i.val < t → x i = y i := by
    induction t with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ t ih =>
      intro i hi
      apply answer i _ (early i (Nat.lt_of_lt_of_le hi ht))
      exact causal i x y fun j hj =>
        ih (by omega) j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hi))
  exact fun i hi => causal i x y (same i.val hi)

/-- A fixed assignment of n distinct requests that change between runs
needs n slots strictly after the first possible changed answer. -/
theorem capacity (cut width : Nat) (size : m = cut + width) (address : K)
    (answer : ∀ i, issue i x = issue i y → issue i x ≠ some address → x i = y i)
    (early : ∀ i : Fin m, i.val < cut → issue i x ≠ some address)
    (slot : Fin n → Fin m) (distinct : ∀ i j, slot i = slot j → i = j)
    (changed : ∀ i, issue (slot i) x ≠ issue (slot i) y) :
    n ≤ width - 1 := by
  have eq := same_until issue causal x y cut address answer early
  let index := fun i => (slot i).val
  have nd : ((List.finRange n).map index).Nodup :=
    (List.nodup_finRange n).map index fun i j ne h => ne (distinct i j (Fin.ext h))
  have sub : (List.finRange n).map index ⊆ List.range' (cut+1) (width-1) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    have late : ¬(slot i).val ≤ cut := fun le => changed i (eq _ le)
    rw [List.mem_range'_1]
    unfold index
    have bound := (slot i).isLt
    omega
  simpa only [List.length_map, List.length_finRange, List.length_range'] using
    nd.length_le_of_subset sub

/-- The last 512 slots in Slots.rearrange cannot contain the changed
answer and serve all 513 affected leaves in the fixed assignment. -/
theorem folded_order (cells labels : Nat) (size : m = cells*256 + labels + 512)
    (address : K)
    (f g : K → W) (same : ∀ k, k ≠ address → f k = g k)
    (supply : Fin m → W)
    (left : ∀ i, x i = (issue i x).elim (supply i) f)
    (right : ∀ i, y i = (issue i y).elim (supply i) g)
    (slot : Fin 513 → Fin m) (distinct : ∀ i j, slot i = slot j → i = j)
    (changed : ∀ i, issue (slot i) x ≠ issue (slot i) y) :
    ∃ i : Fin m, i.val < cells*256 + labels ∧ issue i x = some address := by
  have answer (i) (eq : issue i x = issue i y) (ne : issue i x ≠ some address) :
      x i = y i := by
    rw [left i, right i, ← eq]
    cases h : issue i x with
    | none => rfl
    | some k => exact same k (fun e => ne (e ▸ h))
  apply Classical.byContradiction
  intro no
  have h := capacity issue causal x y (cells*256 + labels) 512 size address answer
    (fun i lt e => no ⟨i, lt, e⟩) slot distinct changed
  omega

#print axioms same_until
#print axioms capacity
#print axioms folded_order
end StarkGen.Zk.Prefix.Seeded.Order
