import StarkGen.FiatShamir.Discharge.BatchValue

/-! Row 49 encodes a pair of field elements. Prove the integer round
trip before specialising to the two sets of five limbs. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem word32 (n : ℕ) (h : n < 2^32) : word (le32 n) 0 = n := by
  simp [word,le32,Nat.toUInt8]
  omega

theorem word_slice (x : Bytes) (i : ℕ) : word (slice x i 4) 0 = word x i := by
  simp [word,slice]

def chunks (u : Fin 2 → Fin 5 → M) : Bytes :=
  (List.finRange 2).flatMap fun j =>
    (List.finRange 5).flatMap fun k => le32 (u j k).val

theorem chunk_at (u : Fin 2 → Fin 5 → M) (j : Fin 2) (k : Fin 5) :
    slice (chunks u) (20*j.val+4*k.val) 4 = le32 (u j k).val := by
  fin_cases j <;> fin_cases k <;> rfl

theorem chunk_word (u : Fin 2 → Fin 5 → M) (j : Fin 2) (k : Fin 5) :
    (word (chunks u) (20*j.val+4*k.val) : M) = u j k := by
  have h : (u j k).val < 2^32 := lt_trans (ZMod.val_lt _) (by decide : p < 2^32)
  rw [← word_slice,chunk_at,word32 _ h,ZMod.natCast_zmod_val]

theorem word_append (x y : Bytes) (i : ℕ) (h : i+3 < x.length) :
    word (x ++ y) i = word x i := by
  simp only [word, List.getElem?_append_left (by omega : i < x.length),
    List.getElem?_append_left (by omega : i+1 < x.length),
    List.getElem?_append_left (by omega : i+2 < x.length),List.getElem?_append_left h]

theorem word_after (x y : Bytes) (i : ℕ) :
    word (x ++ y) (x.length+i) = word y i := by
  simp [word, add_assoc,List.getElem?_append_right]

theorem encoded_pair (a b : G) :
    readG (encodeG a ++ encodeG b) 0 = a ∧ readG (encodeG a ++ encodeG b) 1 = b := by
  have len : (encodeG a).length = 40 := rfl
  constructor
  · apply limbs.injective
    rw [readG,Equiv.apply_symm_apply]
    funext j k
    rw [Nat.mul_zero,zero_add,word_append _ _ _ (by omega)]
    exact chunk_word (limbs a) j k
  · apply limbs.injective
    rw [readG,Equiv.apply_symm_apply]
    funext j k
    rw [Nat.mul_one,add_assoc,← len,word_after]
    exact chunk_word (limbs b) j k

#print axioms word32
#print axioms chunk_word
#print axioms encoded_pair
end StarkGen.FiatShamir.Discharge.Rust
