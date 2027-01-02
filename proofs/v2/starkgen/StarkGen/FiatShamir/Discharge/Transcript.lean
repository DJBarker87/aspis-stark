import StarkGen.FiatShamir.Grammar

/-!
# The opening transcript of the Rust verifier (`crates/solmath-stark/src/transcript.rs`)

Byte-level mirrors of `Transcript::new`, `Transcript::absorb`, `Transcript::block`
and `Transcript::scalar_g` at revision `d13ac37aa2b`, against a hash function
`h : Bytes → Digest`. Each function returns the new state and the hash
inputs in request order, so a verifier run can be compared with an oracle log.

`absorb_prev` and `absorb_row` are the two facts the log reader uses: the
first 32 bytes of an absorbed row are the previous state (the predecessor
digest of the key), and byte 33 is `0xa0 + row`. `absorb_openFramed` gives
the opening-row frame of `Grammar.lean` when the payload length is the
length the grammar expects for that row.

Statement class: definitions and byte lemmas (deterministic).
-/

open V2.Sound.RO
open StarkGen.Bytecode

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open StarkGen.FiatShamir

variable (h : Bytes → Digest)

/-- `Transcript::new`: `H(domain || variant || semantic_state)`. -/
def newInput (domain : Bytes) (variant : UInt8) (s : Digest) : Bytes :=
  domain ++ [variant] ++ octets s

def tNew (domain : Bytes) (variant : UInt8) (s : Digest) : Digest :=
  h (newInput domain variant s)

/-- `Transcript::absorb`: header `state || 0 || 0xa0+row || le32 len`, then the payload. -/
def absorbInput (s : Digest) (r : ℕ) (p : Bytes) : Bytes :=
  octets s ++ [0, (160 + r).toUInt8] ++ le32 p.length ++ p

def tAbsorb (s : Digest) (r : ℕ) (p : Bytes) : Digest := h (absorbInput s r p)

/-- `Transcript::block`: absorb, then `H(state || 1)` is the block and `H(state || 2)`
the next state. Returns (block, next state, hash inputs). -/
def tBlock (s : Digest) (r : ℕ) (p : Bytes) : Digest × Digest × List Bytes :=
  let a := tAbsorb h s r p
  (h (octets a ++ [1]), h (octets a ++ [2]), [absorbInput s r p, octets a ++ [1], octets a ++ [2]])

/-- `Transcript::scalar_g`: two blocks `H(state || 1 || 0)`, `H(state || 1 || 1)`,
next state `H(state || 2)`. -/
def tScalarG (s : Digest) (r : ℕ) (p : Bytes) : (Digest × Digest) × Digest × List Bytes :=
  let a := tAbsorb h s r p
  ((h (octets a ++ [1, 0]), h (octets a ++ [1, 1])), h (octets a ++ [2]),
    [absorbInput s r p, octets a ++ [1, 0], octets a ++ [1, 1], octets a ++ [2]])

theorem octets_getElem (d : Digest) (j : Fin 32) :
    (octets d)[j.val]? = some ((finFunctionFinEquiv (m := 256) (n := 32)).symm d j).val.toUInt8 := by
  rw [octets, List.getElem?_ofFn, dite_eq_left j.isLt]

/-- The previous state is the first 32 bytes of every absorbed row. -/
theorem absorb_prev (s : Digest) (r : ℕ) (p : Bytes) : digest (absorbInput s r p) 0 = s := by
  unfold digest
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  have hget : (absorbInput s r p)[0 + j.val]? = (octets s)[j.val]? := by
    unfold absorbInput
    rw [List.append_assoc, List.append_assoc, zero_add,
      List.getElem?_append_left (by rw [octets_length]; exact j.isLt)]
  apply Fin.ext
  change ((absorbInput s r p)[0 + j.val]?.getD 0).toNat = _
  rw [hget, octets_getElem]
  simp only [Option.getD_some, Nat.toUInt8]
  exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm s j).isLt

theorem absorb_drop (s : Digest) (r : ℕ) (p : Bytes) :
    (absorbInput s r p).drop 32 = [0, (160 + r).toUInt8] ++ le32 p.length ++ p := by
  unfold absorbInput
  rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by simp [octets_length])]
  simp [octets_length]

theorem le32_length (n : ℕ) : (le32 n).length = 4 := rfl

theorem absorb_length (s : Digest) (r : ℕ) (p : Bytes) :
    (absorbInput s r p).length = 38 + p.length := by
  simp [absorbInput, octets_length, le32_length]; omega

/-- Byte 33 of an absorbed row is `0xa0 + row`, so `Grammar.row` returns the row. -/
theorem absorb_row (s : Digest) (r : ℕ) (hr : r < 96) (p : Bytes) :
    row (absorbInput s r p) = r := by
  have h33 : (absorbInput s r p)[33]? = some (160 + r).toUInt8 := by
    have := congrArg (fun l : Bytes => l[1]?) (absorb_drop s r p)
    simp only [List.getElem?_drop] at this
    rw [this]; rfl
  unfold row
  rw [h33, Option.getD_some]
  have : ((160 + r).toUInt8).toNat = 160 + r := Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

/-- An absorbed opening row has the frame the grammar expects, when the payload
has the grammar's length for that row. -/
theorem absorb_openFramed (d : Description) (s : Digest) (r : ℕ) (hr : r < 96) (p : Bytes)
    (hm : openShape d r = some p.length) :
    openFramed d (absorbInput s r p) r := by
  refine ⟨p.length, hm, absorb_length s r p, ?_⟩
  rw [absorb_drop]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero,
    List.cons.injEq, true_and]
  first
    | exact List.take_left' (le32_length _)
    | simp [le32]

#print axioms absorb_prev
#print axioms absorb_row
#print axioms absorb_length
#print axioms absorb_openFramed

end StarkGen.FiatShamir.Discharge.Rust
