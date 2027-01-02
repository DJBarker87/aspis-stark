import StarkGen.Bytecode.PaymentV2
namespace StarkGen.Bytecode.Payment

def earlier (a b : Entry) := decide (runOrder a ≤ runOrder b)
def SortedAs (xs ys : List Entry) : Prop := xs.mergeSort earlier = ys

/-- Structural fuel avoids reducing the well-founded recursor in List.merge. -/
def mergeN : ℕ → List Entry → List Entry → List Entry
  | 0, _, _ => []
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x::xs, y::ys =>
    if earlier x y then x :: mergeN n xs (y::ys) else y :: mergeN n (x::xs) ys

theorem mergeN_eq (n : ℕ) (xs ys : List Entry) (h : xs.length + ys.length < n) :
    mergeN n xs ys = xs.merge ys earlier := by
  induction n generalizing xs ys with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => rw [mergeN,List.nil_merge]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeN]
      | cons y ys =>
        rw [mergeN,List.merge]
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] at * <;> omega

theorem leaf (e : Entry) : SortedAs [e] [e] := List.mergeSort_singleton e

theorem sortNode {l r a b c : List Entry} (x : SortedAs l a) (y : SortedAs r b)
    (h : decide (r.length ≤ l.length ∧ l.length ≤ r.length + 1) = true)
    (m : mergeN (a.length+b.length+1) a b = c) : SortedAs (l ++ r) c := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  rw [mergeN_eq _ _ _ (by omega)] at m
  unfold SortedAs at *
  rw [List.mergeSort_append _ _ h₁ h₂,x,y,m]

def Grouped (es : List Entry) (rs : List CopyRun) := es.foldr pushEntry [] = rs

theorem prepend {es rs xs out} (h : Grouped es rs) (k : xs.foldr pushEntry rs = out) :
    Grouped (xs ++ es) out := by
  unfold Grouped at *
  rw [List.foldr_append,h,k]

theorem schedule {es rs} (h : SortedAs table.entries es) (k : Grouped es rs) :
    compileRuns table = rs := by
  change (table.entries.mergeSort earlier).foldr pushEntry [] = _
  rw [show table.entries.mergeSort earlier = es from h]
  exact k
#print axioms schedule
end StarkGen.Bytecode.Payment
