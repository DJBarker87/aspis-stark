import Init

/-! The OOD advance and the indexed leaf salt, before hashing.
A parser may depend on the entire description. Each law concerns the
format for all 32-byte arguments, independently of any execution. -/
namespace StarkGen.FiatShamir.SaltAdvance

abbrev Bytes := List UInt8
abbrev Word := { x : Bytes // x.length = 32 }

def le32 (i : Nat) : Bytes :=
  [i.toUInt8, (i / 256).toUInt8, (i / 65536).toUInt8, (i / 16777216).toUInt8]

def salt (seed : Word) (i : Nat) : Bytes := seed.val ++ le32 i

def advance (state : Word) (counters : Bytes) : Bytes :=
  state.val ++ [2] ++ counters

theorem equal_input (s : Word) :
    advance s [0,0,0] = salt s 2 ∧ (salt s 2).length = 36 := by
  constructor
  · rw [advance, List.append_assoc]
    rfl
  · rw [salt, List.length_append, s.property]
    rfl

/-- OOD points, attempts per point, leaves per tree. The salt law
only asks for one tree. The advance law includes the all-first-try case. -/
def Exclusive (points attempts leaves : Nat) (isAdvance : Bytes → Prop) : Prop :=
  (∀ (s : Word) (cs : Bytes), cs.length = points →
    (∀ c ∈ cs, c.toNat < attempts) → isAdvance (advance s cs)) ∧
  (∀ (seed : Word) (i : Nat), i < leaves → ¬ isAdvance (salt seed i))

theorem exclusive_iff {points attempts leaves : Nat} (ha : 0 < attempts) (hl : 2 < leaves) :
    (∃ p, Exclusive points attempts leaves p) ↔ points ≠ 3 := by
  constructor
  · rintro ⟨p, next, leaf⟩ rfl
    let s : Word := ⟨List.replicate 32 0, List.length_replicate⟩
    have h := next s [0,0,0] rfl (by
      intro c hc
      have eq : c = 0 := by simpa using hc
      rw [eq]
      exact ha)
    rw [(equal_input s).1] at h
    exact leaf s 2 hl h
  · intro ne
    refine ⟨fun x => x.length ≠ 36, ?_, ?_⟩
    · intro s cs len _
      change (advance s cs).length ≠ 36
      rw [advance, List.length_append, List.length_append, s.property, len]
      have h : ([2] : Bytes).length = 1 := rfl
      omega
    · intro seed i _ h
      apply h
      rw [salt, List.length_append, seed.property]
      rfl

/-- The common protocol of payment.v1 and payment.v2 has n=10, b=13,
three points and sixteen attempts. A registration rule on D may inspect
any fields, and the classifier may be specialised to each d. -/
theorem no_payment_rule {D : Type} (payment : D) (accept : D → Prop)
    (points attempts leaves : D → Nat) (hp : points payment = 3)
    (ha : attempts payment = 16) (hl : leaves payment = 2^(10+13-2)) :
    ¬ (accept payment ∧ ∀ d, accept d →
      ∃ p, Exclusive (points d) (attempts d) (leaves d) p) := by
  rintro ⟨ok, parse⟩
  have h := parse payment ok
  rw [hp, ha, hl] at h
  exact (exclusive_iff (attempts := 16) (leaves := 2^(10+13-2)) (by decide) (by decide)).mp h rfl

#print axioms equal_input
#print axioms exclusive_iff
#print axioms no_payment_rule

end StarkGen.FiatShamir.SaltAdvance
