import Init

/-! Short verifier requests, before and after identifying their state producer.
The inputs of sample_ood and sample_affine_g have a common byte grammar. -/
namespace StarkGen.FiatShamir.Stream

abbrev Bytes := List UInt8
abbrev State := { x : Bytes // x.length = 32 }

def candidate (s : State) (draw counter : UInt8) : Bytes :=
  s.val ++ [1, draw, counter]

def component (s : State) (col part : UInt8) : Bytes :=
  s.val ++ [1, col, part]

theorem same_request (s : State) :
    candidate s 1 0 = component s 1 0 ∧ (candidate s 1 0).length = 35 := by
  refine ⟨rfl, ?_⟩
  rw [candidate, List.length_append, s.property]
  rfl

/-- A byte-only test for OOD versus affine, quantified over all state
arguments as in the parser laws for the opening domain and the parent. -/
def Exclusive (points attempts cols : Nat) (isOOD : Bytes → Prop) : Prop :=
  (∀ (s : State) (i c : UInt8), i.toNat < points → c.toNat < attempts →
    isOOD (candidate s i c)) ∧
  (∀ (s : State) (j k : UInt8), 0 < j.toNat → j.toNat < cols → k.toNat < 2 →
    ¬ isOOD (component s j k))

theorem exclusive_iff {points attempts cols : Nat} (ha : 0 < attempts) (hc : 1 < cols) :
    (∃ p, Exclusive points attempts cols p) ↔ points ≤ 1 := by
  constructor
  · rintro ⟨p, ood, affine⟩
    apply Nat.le_of_not_lt
    intro h
    have hp : 1 < points := by omega
    let s : State := ⟨List.replicate 32 0, List.length_replicate⟩
    exact affine s 1 0 (by decide) hc (by decide) (ood s 1 0 hp ha)
  · intro hp
    refine ⟨fun x => x[33]? = some 0, ?_, ?_⟩
    · intro s i c hi _
      have hz : i = 0 := UInt8.toNat_inj.mp (show i.toNat = 0 by omega)
      subst i
      change (s.val ++ [1, (0 : UInt8), c])[33]? = some 0
      rw [List.getElem?_append_right (by rw [s.property]; decide), s.property]
      rfl
    · intro s j k hj _ _ h
      change (s.val ++ [1, j, k])[33]? = some 0 at h
      rw [List.getElem?_append_right (by rw [s.property]; decide), s.property] at h
      have hz : j = 0 := Option.some.inj h
      subst j
      exact Nat.lt_irrefl 0 hj

/-- Common values of the two frozen payment sections, with arbitrary
registration and per-description parser. -/
theorem no_payment_rule {D : Type} (pay : D) (accept : D → Prop)
    (points attempts cols : D → Nat) (hp : points pay = 3)
    (ha : attempts pay = 16) (hc : cols pay = 27 + 2 + 1) :
    ¬ (accept pay ∧ ∀ d, accept d → ∃ p, Exclusive (points d) (attempts d) (cols d) p) := by
  rintro ⟨ok, parse⟩
  have h := parse pay ok
  rw [hp, ha, hc] at h
  exact (by decide : ¬ 3 ≤ 1) ((exclusive_iff (by decide) (by decide)).mp h)

/-- A parser can recover the common state and suffix without a row. -/
def split (x : Bytes) : Bytes × Bytes := (x.take 32, x.drop 32)

theorem split_request (s : State) (tail : Bytes) :
    split (s.val ++ tail) = (s.val, tail) := by
  rcases s with ⟨xs, len⟩
  change ((xs ++ tail).take 32, (xs ++ tail).drop 32) = (xs, tail)
  rw [← len, List.take_left, List.drop_left]

/-- The claims absorption has a record tag. The opening absorption has
no tag. The payload counts are in quintic elements. Equal requests made
after these two absorptions would require equal outputs on distinct inputs. -/
theorem equal_requires_equal_outputs (H : Bytes → State) (claims opening : Bytes)
    (m n : Nat) (hc : claims.length = 39 + 20*m) (ho : opening.length = 38 + 20*n)
    (i c j k : UInt8) (eq : candidate (H claims) i c = component (H opening) j k) :
    claims ≠ opening ∧ H claims = H opening ∧ i = j ∧ c = k := by
  have h := congrArg split eq
  rw [candidate, component, split_request, split_request] at h
  have parts := Prod.mk.inj h
  have ij := List.cons.inj (List.cons.inj parts.2).2
  refine ⟨?_, Subtype.ext parts.1, ij.1, (List.cons.inj ij.2).1⟩
  intro e
  rw [e] at hc
  omega

#print axioms same_request
#print axioms exclusive_iff
#print axioms no_payment_rule
#print axioms split_request
#print axioms equal_requires_equal_outputs

end StarkGen.FiatShamir.Stream
