import Init

/-!
The byte separation used by Exchange.separated and parse_reseed.
Only the byte strings enter this question, before a hash is evaluated.
-/
namespace StarkGen.FiatShamir

abbrev Bytes := List UInt8
abbrev Digest := { xs : Bytes // xs.length = 32 }

def parent (l r : Digest) : Bytes := [0x52, 2] ++ l.val ++ r.val

def opening (domain : Bytes) (variant : UInt8) (state : Digest) : Bytes :=
  domain ++ [variant] ++ state.val

/-- The opening domain length check in solmath-stark-air/src/validate.rs. -/
def lengthOK (domain : Bytes) : Prop := 1 ≤ domain.length ∧ domain.length ≤ 255

/-- The final byte of the left child occupies the variant position. -/
def domainOf (tail : Bytes) : Bytes := [0x52, 2] ++ tail

def leftChild (tail : Bytes) (h : tail.length = 31) (variant : UInt8) : Digest :=
  ⟨tail ++ [variant], by rw [List.length_append, h]; rfl⟩

theorem coincident_inputs (tail : Bytes) (h : tail.length = 31) (variant : UInt8) :
    lengthOK (domainOf tail) ∧
    ∀ state : Digest,
      opening (domainOf tail) variant state = parent (leftChild tail h variant) state := by
  constructor
  · unfold lengthOK domainOf
    rw [List.length_append, h]
    decide
  · intro state
    exact congrArg (· ++ state.val) (List.append_assoc [0x52, 2] tail [variant])

/-- Even for a parser specialised to a fixed domain and variant, testing
whether its result is Key.parent cannot satisfy both payment parsing laws. -/
theorem no_exclusive_parse (tail : Bytes) (h : tail.length = 31) (variant : UInt8) :
    ¬ ∃ isParent : Bytes → Prop,
      (∀ l r : Digest, isParent (parent l r)) ∧
      (∀ state : Digest, ¬ isParent (opening (domainOf tail) variant state)) := by
  rintro ⟨isParent, branch, reseed⟩
  let l := leftChild tail h variant
  apply reseed l
  rw [(coincident_inputs tail h variant).2 l]
  exact branch _ _

/-- The 25-byte domain case has a different input size from a parent. -/
theorem length25 (domain : Bytes) (h : domain.length = 25)
    (variant : UInt8) (state l r : Digest) :
    (opening domain variant state).length = 58 ∧ opening domain variant state ≠ parent l r := by
  have size : (opening domain variant state).length = 58 := by
    rw [opening, List.length_append, List.length_append, h, state.property]
    rfl
  refine ⟨size, fun eq => ?_⟩
  rw [eq, parent, List.length_append, List.length_append, l.property, r.property] at size
  contradiction

/-- An advance with three OOD counters also differs in size from a parent. -/
theorem advance3 (state l r : Digest) (a b c : UInt8) :
    (state.val ++ [2,a,b,c]).length = 36 ∧ state.val ++ [2,a,b,c] ≠ parent l r := by
  have size : (state.val ++ [2,a,b,c]).length = 36 := by
    rw [List.length_append, state.property]
    rfl
  refine ⟨size, fun eq => ?_⟩
  rw [eq, parent, List.length_append, List.length_append, l.property, r.property] at size
  contradiction

#print axioms coincident_inputs
#print axioms no_exclusive_parse
#print axioms length25
#print axioms advance3

end StarkGen.FiatShamir
