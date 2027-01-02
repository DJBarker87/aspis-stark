import StarkGen.FiatShamir.Discharge.SlotAddress

/-! Reconstruct the state of a squeeze from its reservation.
Rows grouped with the seed or the equality challenge have empty payloads. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}

theorem digest_take (h : 32 ≤ x.length) : octets (digest x 0) = x.take 32 := by
  rw [octets,digest,Equiv.symm_apply_apply]
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_take]
  simp [List.getElem?_eq_getElem (show i < x.length by simp at hi; omega)]

theorem split_input {s : Bytes} (hs : x.drop 32 = s) (hne : s ≠ []) :
    x = octets (digest x 0) ++ s := by
  have h : 32 ≤ x.length := by
    by_contra hn
    exact hne (hs.symm.trans (List.drop_eq_nil_of_le (by omega)))
  rw [digest_take h,← hs,List.take_append_drop]

def wordAt (w : Words N) (k : ℕ) := if h : k < N then w ⟨k,h⟩ else 0

theorem producer_word (v : GenLift d reg fmt e u N z l)
    {n k : ℕ} {h : n ≤ N} (hp : genProducer (history u v.offers n h) a = some (k,x)) :
    wordAt v.offers k = a ∧ z.lookup x = some a := by
  obtain ⟨i,hk,_,p,hw,_⟩ := producer_sound n h hp
  subst k
  rw [wordAt,dite_eq_left i.isLt]
  exact ⟨hw,(lookup_at v p).trans (congrArg some hw)⟩

def advanceState (z : Trace) (a : Digest) := (z.lookup (octets a ++ [2])).getD 0
def emptyState (z : Trace) (a : Digest) (r : ℕ) :=
  (z.lookup (semanticInput a r (0 :: le32 0))).getD 0

def backState (z : Trace) (a : Digest) (start : ℕ) : ℕ → Digest
  | 0 => if start = 0 then emptyState z a 0 else a
  | n+1 => emptyState z (advanceState z (backState z a start n)) (start+n+1)

theorem empty_input {r : ℕ} (hf : semFramed d x r)
    (hr : r ≤ 3 ∨ (5 ≤ r ∧ r ≤ d.shape.n+4)) :
    x = semanticInput (digest x 0) r (0 :: le32 0) := by
  obtain ⟨tag,m,hs,hl,ht⟩ := hf
  have h : r ≤ 3 ∨ (5 ≤ r ∧ r ≤ d.shape.n + 5) := by omega
  rw [semShape,ite_eq_left h] at hs
  cases Option.some.inj hs
  rw [List.take_of_length_le (by rw [List.length_drop]; omega)] at ht
  exact split_input ht (by simp)

theorem back_value (v : GenLift d reg fmt e u N z l) {n start k : ℕ} {h : n ≤ N}
    (m : ℕ) (hs : (start = 0 ∧ m ≤ 3) ∨ (start = 5 ∧ start+m ≤ d.shape.n+4))
    (hp : genProducer (history u v.offers n h) a = some (k,x)) {base : ℕ}
    (hb : genBack d fmt (history u v.offers n h) start m k x = some base) :
    a = backState z (wordAt v.offers base) start m := by
  induction m generalizing k x a with
  | zero =>
    rw [genBack] at hb
    split at hb
    · contradiction
    rename_i hf
    split at hb
    · rename_i he
      subst start
      obtain ⟨⟨j,y⟩,hy,hj⟩ := Option.bind_eq_some_iff.mp hb
      dsimp only at hj
      split at hj <;> try contradiction
      cases Option.some.inj hj
      have hx := (producer_word v hp).2
      have eq := empty_input (not_not.mp hf) (by omega)
      rw [backState,ite_eq_left rfl,(producer_word v hy).1,emptyState,← eq,hx]
      rfl
    · rename_i he
      cases Option.some.inj hb
      rw [backState,ite_eq_right he,(producer_word v hp).1]
  | succ m ih =>
    rw [genBack] at hb
    split at hb
    · contradiction
    rename_i hf
    obtain ⟨⟨_,y⟩,hy,hb⟩ := Option.bind_eq_some_iff.mp hb
    dsimp only at hb
    split at hb
    · contradiction
    rename_i hadv
    obtain ⟨⟨j,t⟩,ht,hb⟩ := Option.bind_eq_some_iff.mp hb
    have eq := empty_input (not_not.mp hf) (by omega)
    have hy' := split_input (not_not.mp hadv) (by simp)
    rw [backState,← ih (by omega) ht hb,advanceState,← hy',(producer_word v hy).2,
      Option.getD_some,emptyState,← eq,(producer_word v hp).2]
    rfl

#print axioms digest_take
#print axioms back_value
end StarkGen.FiatShamir.Discharge.Rust
