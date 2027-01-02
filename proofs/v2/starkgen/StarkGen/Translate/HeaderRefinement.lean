import SolmathStarkAirHeader.Funs
import StarkGen.Bytecode.Wire

/-!
# First-slice decoder refinement: header, flags, and section directory

Connects the Aeneas-translated Rust header decoder `SolmathStarkAirHeader.air.view_header`
and flag validator `SolmathStarkAirHeader.format.valid_v2_flags` (extracted from
`crates/solmath-stark-air/src/{air,format}.rs`) to the Lean wire decoder
`StarkGen.Bytecode.Wire.directory`, `Wire.flagWord`, and `Checks.formatOk`
used by `StarkGen.Bytecode.Registered`.
-/

namespace StarkGen.Translate.Header

open Aeneas Aeneas.Std Result ControlFlow
open SolmathStarkAirHeader
open StarkGen.Bytecode

/-- Byte list view of a Rust `&[u8]` slice matching `Wire.Bytes`. -/
def sliceBytes (b : Slice Std.U8) : Wire.Bytes :=
  b.val.map (fun u => u.val)

@[simp] theorem sliceBytes_length (b : Slice Std.U8) : (sliceBytes b).length = b.val.length := by
  simp [sliceBytes]

private theorem drop_cons_of_lt {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem slice_index_usize_eq (b : Slice Std.U8) (i : Std.Usize) (hi : i.val < b.val.length) :
    Slice.index_usize b i = Result.ok (b.val[i.val]) := by
  have hget : b[i]? = some (b.val[i.val]) := by
    change b.val[i.val]? = some (b.val[i.val])
    exact List.getElem?_eq_getElem hi
  simp [Slice.index_usize, hget]

private theorem array_index_usize_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = Result.ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  have hi' : i.val < a.val.length := by rw [a.property]; exact hi
  have hget : a[i]? = some (a.val[i.val]'hi') := by
    change a.val[i.val]? = some (a.val[i.val]'hi')
    exact List.getElem?_eq_getElem hi'
  simp [Array.index_usize, hget]

private theorem array_index_mut_usize_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Array.index_mut_usize a i =
      Result.ok (a.val[i.val]'(by rw [a.property]; exact hi), Aeneas.Std.Array.set a i) := by
  simp [Array.index_mut_usize, array_index_usize_eq a i hi]

private theorem fromLEBytes_cons_toNat (b : BitVec 8) (l : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: l)).toNat = b.toNat + 256 * (BitVec.fromLEBytes l).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlt : b.toNat < 2 ^ 8 := b.isLt
  have hrhs : (b.toNat + 256 * (BitVec.fromLEBytes l).toNat).testBit j =
      if j < 8 then b.toNat.testBit j else (BitVec.fromLEBytes l).toNat.testBit (j - 8) := by
    rw [show b.toNat + 256 * (BitVec.fromLEBytes l).toNat =
        2 ^ 8 * (BitVec.fromLEBytes l).toNat + b.toNat by omega]
    exact Nat.testBit_two_pow_mul_add (a := (BitVec.fromLEBytes l).toNat) (b := b.toNat) hlt j
  rw [hrhs]
  by_cases hj : j < 8 * (b :: l).length
  · have h1 := BitVec.fromLEBytes_getElem (b :: l) j hj
    have hlhs : (BitVec.fromLEBytes (b :: l)).toNat.testBit j = (BitVec.fromLEBytes (b :: l))[j]'hj := by
      rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]
    rw [hlhs, h1]
    split_ifs with hj8
    · have hdiv : j / 8 = 0 := Nat.div_eq_of_lt hj8
      have hmod : j % 8 = j := Nat.mod_eq_of_lt hj8
      simp [hdiv, hmod, Nat.testBit]
    · have hj' : j - 8 < 8 * l.length := by simp at hj; omega
      have h2 := BitVec.fromLEBytes_getElem l (j - 8) hj'
      have h2' : (BitVec.fromLEBytes l).toNat.testBit (j - 8) = (BitVec.fromLEBytes l)[j - 8]'hj' := by
        rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]
      rw [h2', h2]
      have hdiv : j / 8 = (j - 8) / 8 + 1 := by omega
      have hmod : j % 8 = (j - 8) % 8 := by omega
      simp [hdiv, hmod]
  · have hlhs : (BitVec.fromLEBytes (b :: l)).toNat.testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (BitVec.fromLEBytes (b :: l)).isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hlhs]
    split_ifs with hj8
    · simp at hj; omega
    · have hj' : 8 * l.length ≤ j - 8 := by simp at hj; omega
      symm
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (BitVec.fromLEBytes l).isLt
        (Nat.pow_le_pow_right (by omega) hj'))

private theorem u16_from_le_bytes_val (b0 b1 : Std.U8) :
    (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])).val = b0.val + 256 * b1.val := by
  have hval : (core.num.U16.from_le_bytes (Array.make 2#usize [b0, b1])).val =
      (BitVec.fromLEBytes [b0.bv, b1.bv]).toNat := by
    unfold core.num.U16.from_le_bytes
    rw [← UScalar.bv_toNat]
    simp only [UScalar.bv, BitVec.toNat_cast]
    rfl
  rw [hval, fromLEBytes_cons_toNat, fromLEBytes_cons_toNat]
  simp only [BitVec.fromLEBytes, BitVec.toNat_ofNat, Nat.zero_mod, UScalar.bv_toNat]
  omega

private theorem u32_from_le_bytes_val (b0 b1 b2 b3 : Std.U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      b0.val + 256 * b1.val + 65536 * (b2.val + 256 * b3.val) := by
  have hval : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat := by
    unfold core.num.U32.from_le_bytes
    rw [← UScalar.bv_toNat]
    simp only [UScalar.bv, BitVec.toNat_cast]
    rfl
  rw [hval, fromLEBytes_cons_toNat, fromLEBytes_cons_toNat,
    fromLEBytes_cons_toNat, fromLEBytes_cons_toNat]
  simp only [BitVec.fromLEBytes, BitVec.toNat_ofNat, Nat.zero_mod, UScalar.bv_toNat]
  omega

private theorem usize_max_eq : Usize.max + 1 = 2 ^ System.Platform.numBits := by
  cases hnb : System.Platform.numBits_eq <;> scalar_tac

private theorem wrapping_add_usize_val (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  have hlt : a.val + b.val < 2 ^ System.Platform.numBits := by have := usize_max_eq; omega
  rw [← UScalar.bv_toNat]
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add, BitVec.toNat_add,
    UScalarTy.Usize_numBits_eq, UScalar.bv_toNat]
  exact Nat.mod_eq_of_lt hlt

private theorem wrapping_mul_usize_val (a b : Std.Usize) (h : a.val * b.val ≤ Usize.max) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  have hlt : a.val * b.val < 2 ^ System.Platform.numBits := by have := usize_max_eq; omega
  rw [← UScalar.bv_toNat]
  simp only [Std.Usize.wrapping_mul, UScalar.wrapping_mul, BitVec.toNat_mul,
    UScalarTy.Usize_numBits_eq, UScalar.bv_toNat]
  exact Nat.mod_eq_of_lt hlt

private theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  have h := usize_max_eq
  cases System.Platform.numBits_eq <;> rename_i hn <;> rw [hn] at h <;> omega

private theorem cast_u32_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  have hx : x.val < 2 ^ 32 := x.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> rename_i hnb <;> rw [hnb]
  · exact Nat.mod_eq_of_lt hx
  · exact Nat.mod_eq_of_lt (by omega)

theorem rd_u16_spec (b : Slice Std.U8) (p : Std.Usize) (hp : p.val + 2 ≤ b.val.length) :
    ∃ w, format.rd_u16 b p = Result.ok w ∧
      w.val = (b.val[p.val]'(by omega)).val + 256 * (b.val[p.val + 1]'(by omega)).val := by
  have hbmax : b.val.length ≤ Usize.max := b.property
  have h1 : (Std.Usize.wrapping_add p 1#usize).val = p.val + 1 :=
    wrapping_add_usize_val p 1#usize (by scalar_tac)
  refine ⟨core.num.U16.from_le_bytes (Array.make 2#usize [b.val[p.val], b.val[p.val + 1]]), ?_, ?_⟩
  · unfold format.rd_u16
    rw [slice_index_usize_eq b p (by omega)]
    simp only [bind_ok, lift]
    rw [slice_index_usize_eq b (Std.Usize.wrapping_add p 1#usize) (by omega)]
    simp only [bind_ok, h1]
  · exact u16_from_le_bytes_val _ _

theorem rd_u32_spec (b : Slice Std.U8) (p : Std.Usize) (hp : p.val + 4 ≤ b.val.length) :
    ∃ w, format.rd_u32 b p = Result.ok w ∧
      w.val = (b.val[p.val]'(by omega)).val + 256 * (b.val[p.val + 1]'(by omega)).val +
        65536 * ((b.val[p.val + 2]'(by omega)).val + 256 * (b.val[p.val + 3]'(by omega)).val) := by
  have hbmax : b.val.length ≤ Usize.max := b.property
  have h1 : (Std.Usize.wrapping_add p 1#usize).val = p.val + 1 :=
    wrapping_add_usize_val p 1#usize (by scalar_tac)
  have h2 : (Std.Usize.wrapping_add p 2#usize).val = p.val + 2 :=
    wrapping_add_usize_val p 2#usize (by scalar_tac)
  have h3 : (Std.Usize.wrapping_add p 3#usize).val = p.val + 3 :=
    wrapping_add_usize_val p 3#usize (by scalar_tac)
  refine ⟨core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val[p.val], b.val[p.val + 1], b.val[p.val + 2], b.val[p.val + 3]]), ?_, ?_⟩
  · unfold format.rd_u32
    rw [slice_index_usize_eq b p (by omega)]
    simp only [bind_ok, lift]
    rw [slice_index_usize_eq b (Std.Usize.wrapping_add p 1#usize) (by omega)]
    simp only [bind_ok, lift]
    rw [slice_index_usize_eq b (Std.Usize.wrapping_add p 2#usize) (by omega)]
    simp only [bind_ok, lift]
    rw [slice_index_usize_eq b (Std.Usize.wrapping_add p 3#usize) (by omega)]
    simp only [bind_ok, h1, h2, h3]
  · exact u32_from_le_bytes_val _ _ _ _

/-- Exact arithmetic specification of `format.valid_v2_flags` on the 16-bit flag word. -/
def validV2FlagsNat (f : ℕ) : Prop :=
  f ≠ 0 ∧ f < 64 ∧
  (f / 32 % 2 = 0 ∨ f % 2 = 0) ∧
  ((f / 8 % 2 = 0 ∧ f / 16 % 2 = 0) ∨ (f % 2 = 1 ∧ ¬(f / 8 % 2 = 1 ∧ f / 16 % 2 = 1)))

instance (f : ℕ) : Decidable (validV2FlagsNat f) := by
  unfold validV2FlagsNat; infer_instance

private theorem flags_all_val : format.FLAGS_ALL = 63#u16 := by
  unfold format.FLAGS_ALL format.FLAG_DECLARED format.FLAG_PREFIX format.FLAG_LANES
    format.FLAG_RUNS format.FLAG_INTERVAL format.FLAG_ACTIVE_RUNS
  decide

private theorem valid_v2_flags_lt64 (k : Fin 64) :
    format.valid_v2_flags ⟨BitVec.ofNat 16 k.val⟩ =
      Result.ok (decide (validV2FlagsNat k.val)) := by
  unfold format.valid_v2_flags
  rw [flags_all_val]
  unfold format.FLAG_DECLARED format.FLAG_PREFIX format.FLAG_INTERVAL format.FLAG_ACTIVE_RUNS
  fin_cases k <;> (simp only [lift, bind_ok, apply_ite Result.ok]; try congr 1)

theorem valid_v2_flags_spec (flags : Std.U16) :
    ∃ res, format.valid_v2_flags flags = Result.ok res ∧ (res = true ↔ validV2FlagsNat flags.val) := by
  by_cases h64 : flags.val < 64
  · have hflags : flags = ⟨BitVec.ofNat 16 flags.val⟩ := by
      apply UScalar.eq_of_val_eq
      change flags.val = (BitVec.ofNat 16 flags.val).toNat
      simp [Nat.mod_eq_of_lt (by omega : flags.val < 2 ^ 16)]
    refine ⟨decide (validV2FlagsNat flags.val), ?_, by simp⟩
    conv_lhs => rw [hflags]
    exact valid_v2_flags_lt64 ⟨flags.val, h64⟩
  · have hne0 : (flags != 0#u16) = true := by
      rw [bne_iff_ne]; intro heq; rw [heq] at h64; exact h64 (by decide)
    have hnot_all : (~~~ format.FLAGS_ALL) = 65472#u16 := by
      rw [flags_all_val]; decide
    have hmask : (flags &&& ~~~ format.FLAGS_ALL) ≠ 0#u16 := by
      rw [hnot_all]
      intro heq
      have hbv : flags.bv &&& 65472#16 = 0#16 := congrArg UScalar.bv heq
      have hbit : ∀ i, 6 ≤ i → i < 16 → flags.bv.getLsbD i = false := by
        intro i hi1 hi2
        have h0 := congrArg (fun v => v.getLsbD i) hbv
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h0
        have hm : (65472#16 : BitVec 16).getLsbD i = true := by
          have : ∀ j : Fin 16, 6 ≤ j.val → (65472#16 : BitVec 16).getLsbD j.val = true := by decide
          exact this ⟨i, hi2⟩ hi1
        simpa [hm] using h0
      have hlt10 : flags.bv.toNat / 64 < 2 ^ 10 := by have := flags.bv.isLt; omega
      have hdiv : flags.bv.toNat / 64 = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.zero_testBit]
        by_cases hj : j < 10
        · have h1 := hbit (6 + j) (by omega) (by omega)
          have h2 : flags.bv.getLsbD (6 + j) = (flags.bv.toNat / 64).testBit j := by
            rw [BitVec.getLsbD, show (64 : ℕ) = 2 ^ 6 by rfl, Nat.testBit_div_two_pow, Nat.add_comm]
          rw [← h2]; exact h1
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt10
            (Nat.pow_le_pow_right (by omega) (by omega)))
      have : flags.val = flags.bv.toNat := by simp
      omega
    have hnotv : ¬ validV2FlagsNat flags.val := fun hv => h64 hv.2.1
    refine ⟨false, ?_, by simp [hnotv]⟩
    unfold format.valid_v2_flags
    simp only [lift, bind_ok, hne0, ↓reduceIte, hmask]

/-- Agreement between `Checks.formatOk` (part of `Registered`) and the translated
version/flag checks for any description `d`. -/
theorem formatOk_flags_agree {d : Description} (hf : formatOk d = true) :
    (d.version = 1 ∧ Wire.flagWord d = 0) ∨
    (d.version = 2 ∧ validV2FlagsNat (Wire.flagWord d)) := by
  simp only [formatOk, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨hlay, hver⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hf
  unfold Wire.flagWord validV2FlagsNat
  unfold layoutOk at hlay
  cases hm : d.masked <;> cases hl : d.lanesOk <;> cases hr : d.runs <;>
    cases hi : d.interval <;> cases ha : d.activeRuns <;>
    simp_all

private theorem array8_len {α : Type} (a : Array α 8#usize) : a.val.length = 8 := by
  have := a.property; simpa using this

/-- The translated `air.view_header_loop0` checks that bytes `0..8` equal `"ASPISAIR"`. -/
private theorem magic_loop_spec (b : Slice Std.U8) (hb : 8 ≤ b.val.length) :
    ∀ k (m : Std.Usize) (ok : Bool), m.val + k = 8 →
      ∃ res, air.view_header_loop0 b m ok = Result.ok res ∧
        (res = true ↔ ok = true ∧ ∀ j (hj : j < 8), m.val ≤ j →
          (b.val[j]'(by omega)).val = (format.MAGIC.val[j]'(by rw [array8_len]; exact hj)).val) := by
  intro k
  induction k with
  | zero =>
    intro m ok hmk
    have hm8 : ¬(m < 8#usize) := by scalar_tac
    unfold air.view_header_loop0; rw [loop]
    simp only [air.view_header_loop0.body, hm8, ↓reduceIte, bind_ok]
    refine ⟨ok, rfl, ?_⟩
    constructor
    · intro h; exact ⟨h, fun j hj hge => by omega⟩
    · intro h; exact h.1
  | succ k ih =>
    intro m ok hmk
    have hlt : m < 8#usize := by scalar_tac
    have hm_lt : m.val < 8 := by omega
    have hm_len : m.val < b.val.length := by omega
    have hm_mlen : m.val < format.MAGIC.val.length := by rw [array8_len]; exact hm_lt
    cases ok with
    | false =>
      unfold air.view_header_loop0; rw [loop]
      simp only [air.view_header_loop0.body, hlt, ↓reduceIte, Bool.false_eq_true, bind_ok]
      exact ⟨false, rfl, by simp⟩
    | true =>
      have hrb := slice_index_usize_eq b m hm_len
      have hrm := array_index_usize_eq format.MAGIC m (by scalar_tac)
      by_cases hneq : (b.val[m.val]'hm_len != format.MAGIC.val[m.val]'hm_mlen) = true
      · refine ⟨false, ?_, ?_⟩
        · have hbody : air.view_header_loop0.body b m true = Result.ok (cont (m, false)) := by
            unfold air.view_header_loop0.body
            simp only [hlt, ↓reduceIte, hrb, hrm, bind_ok, hneq]
          unfold air.view_header_loop0; rw [loop]
          simp only [hbody, bind_ok]
          rw [loop]
          simp only [air.view_header_loop0.body, hlt, ↓reduceIte, Bool.false_eq_true, bind_ok]
        · simp only [Bool.false_eq_true, false_iff, not_and, not_forall, true_implies]
          refine ⟨m.val, hm_lt, le_rfl, ?_⟩
          intro heq
          have : b.val[m.val]'hm_len = format.MAGIC.val[m.val]'hm_mlen := UScalar.eq_of_val_eq heq
          simp [this] at hneq
      · have hneq_f : (b.val[m.val]'hm_len != format.MAGIC.val[m.val]'hm_mlen) = false := by
          cases h : (b.val[m.val]'hm_len != format.MAGIC.val[m.val]'hm_mlen) <;> simp_all
        have heq_u8 : b.val[m.val]'hm_len = format.MAGIC.val[m.val]'hm_mlen := by
          by_contra hne
          exact hneq (bne_iff_ne.mpr hne)
        have hadd : (Std.Usize.wrapping_add m 1#usize).val = m.val + 1 :=
          wrapping_add_usize_val m 1#usize (by have := usize_max_ge; scalar_tac)
        obtain ⟨res, hres, hiff⟩ := ih (Std.Usize.wrapping_add m 1#usize) true (by omega)
        have hbody : air.view_header_loop0.body b m true =
            Result.ok (cont (Std.Usize.wrapping_add m 1#usize, true)) := by
          unfold air.view_header_loop0.body
          simp only [hlt, ↓reduceIte, hrb, hrm, bind_ok, hneq_f, Bool.false_eq_true, lift]
        refine ⟨res, ?_, ?_⟩
        · unfold air.view_header_loop0; rw [loop]
          simp only [hbody, bind_ok]
          exact hres
        · rw [hiff]
          constructor
          · rintro ⟨_, hrest⟩
            refine ⟨rfl, fun j hj hge => ?_⟩
            by_cases hjm : j = m.val
            · subst hjm; exact congrArg UScalar.val heq_u8
            · exact hrest j hj (by omega)
          · rintro ⟨_, hall⟩
            exact ⟨rfl, fun j hj hge => hall j hj (by omega)⟩

private theorem magic_bytes_eq (b : Slice Std.U8) (hb : 8 ≤ b.val.length) :
    (∀ j (hj : j < 8), 0 ≤ j →
      (b.val[j]'(by omega)).val = (format.MAGIC.val[j]'(by rw [array8_len]; exact hj)).val) ↔
    (sliceBytes b).take 8 = [65, 83, 80, 73, 83, 65, 73, 82] := by
  have htake : (sliceBytes b).take 8 = List.ofFn (fun j : Fin 8 => (b.val[j.val]'(by omega)).val) := by
    apply List.ext_getElem
    · simp only [List.length_take, sliceBytes_length, List.length_ofFn]; omega
    · intro i hi1 hi2
      simp only [List.getElem_take, sliceBytes, List.getElem_map, List.getElem_ofFn]
  have hmagic : ([65, 83, 80, 73, 83, 65, 73, 82] : List ℕ) =
      List.ofFn (fun j : Fin 8 => (format.MAGIC.val[j.val]'(by rw [array8_len]; exact j.isLt)).val) := by
    have hvals : format.MAGIC.val.map UScalar.val = [65, 83, 80, 73, 83, 65, 73, 82] := by
      unfold format.MAGIC Array.make
      change List.map UScalar.val [65#u8, 83#u8, 80#u8, 73#u8, 83#u8, 65#u8, 73#u8, 82#u8] = _
      decide
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi8 : i < 8 := by simpa using hi1
      have hml : i < format.MAGIC.val.length := by rw [array8_len]; exact hi8
      have hget := congrArg (fun l => l[i]?) hvals
      rw [List.getElem?_map, List.getElem?_eq_getElem hml, List.getElem?_eq_getElem hi8] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      simp only [List.getElem_ofFn]
      exact hget.symm
  rw [htake, hmagic, List.ofFn_inj]
  constructor
  · intro h; funext j; exact h j.val j.isLt (Nat.zero_le _)
  · intro h j hj _; exact congrFun h ⟨j, hj⟩

/-- Notice Aeneas emitted identical copies `view_header_loop1`..`view_header_loop8` for the
section-directory loop across the eight control-flow branches of `view_header`. -/
private theorem loop_copies_eq :
    air.view_header_loop2 = air.view_header_loop1 ∧
    air.view_header_loop3 = air.view_header_loop1 ∧
    air.view_header_loop4 = air.view_header_loop1 ∧
    air.view_header_loop5 = air.view_header_loop1 ∧
    air.view_header_loop6 = air.view_header_loop1 ∧
    air.view_header_loop7 = air.view_header_loop1 ∧
    air.view_header_loop8 = air.view_header_loop1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Helper for reading the `j`-th section length from bytes `16 + 4*j .. 16 + 4*j + 4`. -/
private def secLenAt (b : Slice Std.U8) (hb : 48 ≤ b.val.length) (j : Fin 8) : ℕ :=
  (b.val[16 + 4 * j.val]'(by omega)).val +
  256 * (b.val[16 + 4 * j.val + 1]'(by omega)).val +
  65536 * ((b.val[16 + 4 * j.val + 2]'(by omega)).val +
    256 * (b.val[16 + 4 * j.val + 3]'(by omega)).val)

private theorem array_set_val {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (x : α) :
    (Aeneas.Std.Array.set a i x).val = a.val.set i.val x := by
  simp [Aeneas.Std.Array.set]

/-- Sum of `secLenAt b hb` over indices `s, s+1, ..., s+k-1`. -/
private def secLenSum (b : Slice Std.U8) (hb : 48 ≤ b.val.length) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if h : s < 8 then secLenAt b hb ⟨s, h⟩ else 0) + secLenSum b hb (s + 1) k

/-- Specification of the 8-section directory loop `view_header_loop1`. -/
private theorem dir_loop_spec (b : Slice Std.U8) (hb : 48 ≤ b.val.length) (hble : b.val.length ≤ 65536) :
    ∀ k (ss sl : Array Std.Usize 8#usize) (pos s : Std.Usize) (ok : Bool)
      (hsk : s.val + k = 8)
      (hpos : pos.val ≤ b.val.length)
      (hinv : ok = true → ∀ j (hj : j < s.val),
        (sl.val[j]'(by rw [array8_len]; omega)).val = secLenAt b hb ⟨j, by omega⟩ ∧
        (ss.val[j]'(by rw [array8_len]; omega)).val = 48 + ((sl.val.take j).map UScalar.val).sum)
      (hpos_eq : ok = true → pos.val = 48 + ((sl.val.take s.val).map UScalar.val).sum),
      ∃ ss' sl' pos' ok',
        air.view_header_loop1 b ss sl pos s ok = Result.ok (ss', sl', pos', ok') ∧
        (ok' = true →
          pos'.val = 48 + (sl'.val.map UScalar.val).sum ∧
          pos'.val ≤ b.val.length ∧
          ∀ j : Fin 8,
            (sl'.val[j.val]'(by rw [array8_len]; exact j.isLt)).val = secLenAt b hb j ∧
            (ss'.val[j.val]'(by rw [array8_len]; exact j.isLt)).val =
              48 + ((sl'.val.take j.val).map UScalar.val).sum) ∧
        (ok = true →
          (∀ j : Fin 8, s.val ≤ j.val → secLenAt b hb j ≤ b.val.length) →
          pos.val + secLenSum b hb s.val k ≤ b.val.length →
          ok' = true) := by
  intro k
  induction k with
  | zero =>
    intro ss sl pos s ok hsk hpos hinv hpos_eq
    have hs8 : s.val = 8 := by omega
    have hstop : ¬(s < format.N_SECTIONS) := by simp only [format.N_SECTIONS]; scalar_tac
    unfold air.view_header_loop1; rw [loop]
    simp only [air.view_header_loop1.body, hstop, ↓reduceIte, bind_ok]
    refine ⟨ss, sl, pos, ok, rfl, ?_, ?_⟩
    · intro hok
      have htake8 : sl.val.take s.val = sl.val := List.take_of_length_le (by rw [array8_len]; omega)
      refine ⟨by rw [← htake8]; exact hpos_eq hok, hpos, fun j => hinv hok j.val (by omega)⟩
    · intro hok _ _; exact hok
  | succ k ih =>
    intro ss sl pos s ok hsk hpos hinv hpos_eq
    have hslt : s < format.N_SECTIONS := by simp only [format.N_SECTIONS]; scalar_tac
    have hs_lt8 : s.val < 8 := by omega
    cases ok with
    | false =>
      unfold air.view_header_loop1; rw [loop]
      simp only [air.view_header_loop1.body, hslt, ↓reduceIte, Bool.false_eq_true, bind_ok]
      exact ⟨ss, sl, pos, false, rfl, by simp, by simp⟩
    | true =>
      have hmax := usize_max_ge
      have hmul4 : (Std.Usize.wrapping_mul 4#usize s).val = 4 * s.val :=
        wrapping_mul_usize_val 4#usize s (by scalar_tac)
      have hoff : (Std.Usize.wrapping_add format.HEADER_BYTES (Std.Usize.wrapping_mul 4#usize s)).val = 16 + 4 * s.val := by
        have h := wrapping_add_usize_val format.HEADER_BYTES (Std.Usize.wrapping_mul 4#usize s)
          (by simp only [format.HEADER_BYTES]; scalar_tac)
        simpa [format.HEADER_BYTES, hmul4] using h
      obtain ⟨w, hw, hw_val⟩ := rd_u32_spec b
        (Std.Usize.wrapping_add format.HEADER_BYTES (Std.Usize.wrapping_mul 4#usize s)) (by omega)
      have hw_sec : w.val = secLenAt b hb ⟨s.val, hs_lt8⟩ := by
        simpa only [hoff, secLenAt] using hw_val
      set lenU : Std.Usize := UScalar.cast .Usize w
      have hlenU : lenU.val = secLenAt b hb ⟨s.val, hs_lt8⟩ := by rw [cast_u32_usize_val, hw_sec]
      have hss_mut := array_index_mut_usize_eq ss s (by scalar_tac)
      have hsl_mut := array_index_mut_usize_eq sl s (by scalar_tac)
      have hsl_len : (Slice.len b).val = b.val.length := by simp [Slice.len]
      by_cases hgt1 : lenU > Slice.len b
      · have hgt1' : b.val.length < secLenAt b hb ⟨s.val, hs_lt8⟩ := by scalar_tac
        have hbody : air.view_header_loop1.body b ss sl pos s true =
            Result.ok (cont (Aeneas.Std.Array.set ss s pos, Aeneas.Std.Array.set sl s lenU, pos, s, false)) := by
          unfold air.view_header_loop1.body
          rw [if_pos hslt, if_pos rfl, lift, bind_ok, lift, bind_ok, hw, bind_ok, lift, bind_ok,
            hss_mut, bind_ok]
          simp only [hsl_mut, bind_ok]
          change (if lenU > Slice.len b then _ else _) = _
          rw [if_pos hgt1]
        refine ⟨Aeneas.Std.Array.set ss s pos, Aeneas.Std.Array.set sl s lenU, pos, false, ?_, by simp, ?_⟩
        · unfold air.view_header_loop1; rw [loop]
          simp only [hbody, bind_ok]
          rw [loop]
          simp only [air.view_header_loop1.body, hslt, ↓reduceIte, Bool.false_eq_true, bind_ok]
        · intro _ hle _
          have := hle ⟨s.val, hs_lt8⟩ (le_refl _)
          omega
      · have hle1 : secLenAt b hb ⟨s.val, hs_lt8⟩ ≤ b.val.length := by scalar_tac
        have hadd_pos : (Std.Usize.wrapping_add pos lenU).val = pos.val + secLenAt b hb ⟨s.val, hs_lt8⟩ := by
          have := wrapping_add_usize_val pos lenU (by scalar_tac)
          omega
        by_cases hgt2 : Std.Usize.wrapping_add pos lenU > Slice.len b
        · have hgt2' : b.val.length < pos.val + secLenAt b hb ⟨s.val, hs_lt8⟩ := by scalar_tac
          have hbody : air.view_header_loop1.body b ss sl pos s true =
              Result.ok (cont (Aeneas.Std.Array.set ss s pos, Aeneas.Std.Array.set sl s lenU, pos, s, false)) := by
            unfold air.view_header_loop1.body
            rw [if_pos hslt, if_pos rfl, lift, bind_ok, lift, bind_ok, hw, bind_ok, lift, bind_ok,
              hss_mut, bind_ok]
            simp only [hsl_mut, bind_ok]
            change (if lenU > Slice.len b then _ else _) = _
            rw [if_neg hgt1, lift, bind_ok]
            change (if Std.Usize.wrapping_add pos lenU > Slice.len b then _ else _) = _
            rw [if_pos hgt2]
          refine ⟨Aeneas.Std.Array.set ss s pos, Aeneas.Std.Array.set sl s lenU, pos, false, ?_, by simp, ?_⟩
          · unfold air.view_header_loop1; rw [loop]
            simp only [hbody, bind_ok]
            rw [loop]
            simp only [air.view_header_loop1.body, hslt, ↓reduceIte, Bool.false_eq_true, bind_ok]
          · intro _ _ hsum
            simp only [secLenSum, hs_lt8, ↓reduceDIte] at hsum
            omega
        · have hle2 : pos.val + secLenAt b hb ⟨s.val, hs_lt8⟩ ≤ b.val.length := by scalar_tac
          have hs1 : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 :=
            wrapping_add_usize_val s 1#usize (by scalar_tac)
          let ss1 : Array Std.Usize 8#usize := Aeneas.Std.Array.set ss s pos
          let sl1 : Array Std.Usize 8#usize := Aeneas.Std.Array.set sl s lenU
          have htake_eq : ∀ j ≤ s.val, sl1.val.take j = sl.val.take j := by
            intro j hj
            apply List.ext_getElem
            · simp [sl1, array_set_val, sl.property]
            · intro i hi1 hi2
              simp only [sl1, array_set_val, List.getElem_take, List.getElem_set]
              have hne : s.val ≠ i := by
                have : i < j := by
                  have hlt_min : i < min j sl1.val.length := by simpa [List.length_take] using hi1
                  omega
                omega
              simp [hne]
          have htake_succ : sl1.val.take (s.val + 1) = sl.val.take s.val ++ [lenU] := by
            rw [List.take_succ, htake_eq s.val (le_refl _)]
            have hsl_len8 : s.val < sl1.val.length := by rw [array8_len]; exact hs_lt8
            have hget : sl1.val[s.val]? = some lenU := by
              rw [List.getElem?_eq_getElem hsl_len8]
              have hlen_sl : s.val < sl.val.length := by rw [array8_len]; exact hs_lt8
              simp [sl1, array_set_val, hlen_sl]
            simp [hget]
          have hinv1 : ∀ j (hj : j < (Std.Usize.wrapping_add s 1#usize).val),
              (sl1.val[j]'(by rw [array8_len]; omega)).val = secLenAt b hb ⟨j, by omega⟩ ∧
              (ss1.val[j]'(by rw [array8_len]; omega)).val = 48 + ((sl1.val.take j).map UScalar.val).sum := by
            intro j hj
            rw [hs1] at hj
            by_cases hjs : j = s.val
            · subst hjs
              have hlen_sl : s.val < sl.val.length := by rw [array8_len]; exact hs_lt8
              have hlen_ss : s.val < ss.val.length := by rw [array8_len]; exact hs_lt8
              refine ⟨?_, ?_⟩
              · have : sl1.val[s.val]'(by rw [array8_len]; exact hs_lt8) = lenU := by
                  simp [sl1, array_set_val, hlen_sl]
                rw [this, hlenU]
              · have : ss1.val[s.val]'(by rw [array8_len]; exact hs_lt8) = pos := by
                  simp [ss1, array_set_val, hlen_ss]
                rw [this, htake_eq s.val (le_refl _)]
                exact hpos_eq rfl
            · have hjl : j < s.val := by omega
              have hne : s.val ≠ j := by omega
              have hprev := hinv rfl j hjl
              refine ⟨?_, ?_⟩
              · have : sl1.val[j]'(by rw [array8_len]; omega) = sl.val[j]'(by rw [array8_len]; omega) := by
                  simp [sl1, array_set_val, List.getElem_set_ne hne]
                rw [this]; exact hprev.1
              · have : ss1.val[j]'(by rw [array8_len]; omega) = ss.val[j]'(by rw [array8_len]; omega) := by
                  simp [ss1, array_set_val, List.getElem_set_ne hne]
                rw [this, htake_eq j (by omega)]; exact hprev.2
          have hpos1 : (Std.Usize.wrapping_add pos lenU).val =
              48 + ((sl1.val.take (Std.Usize.wrapping_add s 1#usize).val).map UScalar.val).sum := by
            rw [hadd_pos, hs1, htake_succ, List.map_append, List.sum_append]
            simp only [List.map_singleton, List.sum_singleton, hlenU]
            have := hpos_eq rfl
            omega
          obtain ⟨ss', sl', pos', ok', hrec, hout, hcomp⟩ :=
            ih ss1 sl1 (Std.Usize.wrapping_add pos lenU) (Std.Usize.wrapping_add s 1#usize) true
              (by omega) (by omega) (fun _ => hinv1) (fun _ => hpos1)
          have hbody : air.view_header_loop1.body b ss sl pos s true =
              Result.ok (cont (ss1, sl1, Std.Usize.wrapping_add pos lenU, Std.Usize.wrapping_add s 1#usize, true)) := by
            unfold air.view_header_loop1.body
            rw [if_pos hslt, if_pos rfl, lift, bind_ok, lift, bind_ok, hw, bind_ok, lift, bind_ok,
              hss_mut, bind_ok]
            simp only [hsl_mut, bind_ok]
            change (if lenU > Slice.len b then _ else _) = _
            rw [if_neg hgt1, lift, bind_ok]
            change (if Std.Usize.wrapping_add pos lenU > Slice.len b then _ else _) = _
            rw [if_neg hgt2]
            simp only [lift, bind_ok]
            rfl
          refine ⟨ss', sl', pos', ok', ?_, hout, ?_⟩
          · unfold air.view_header_loop1; rw [loop]
            simp only [hbody, bind_ok]
            exact hrec
          · intro _ hle hsum
            apply hcomp rfl (fun j hj => hle j (by omega))
            simp only [secLenSum, hs_lt8, ↓reduceDIte] at hsum
            rw [hadd_pos, hs1]; omega

private theorem many_byte_8_run (b : Slice Std.U8) (hb : 8 ≤ b.val.length) (tail : Wire.Bytes) :
    (Wire.many Wire.byte 8).run ((sliceBytes b).take 48 ++ tail) =
      some ((sliceBytes b).take 8, ((sliceBytes b).drop 8).take 40 ++ tail) := by
  have hsplit : (sliceBytes b).take 48 = (sliceBytes b).take 8 ++ ((sliceBytes b).drop 8).take 40 := by
    have := List.take_add (l := sliceBytes b) (i := 8) (j := 40)
    simpa using this
  have hrun : ∀ n (l t : Wire.Bytes), (∀ x ∈ l, x < 256) → l.length = n →
      (Wire.many Wire.byte n).run (l ++ t) = some (l, t) := by
    intro n
    induction n with
    | zero =>
      intro l t _ hl
      cases l with
      | nil => simp [Wire.many]
      | cons _ _ => simp at hl
    | succ n ih =>
      intro l t hall hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        have hx : x < 256 := hall x (by simp)
        have hxs : ∀ y ∈ xs, y < 256 := fun y hy => hall y (by simp [hy])
        simp only [Wire.many, StateT.run_bind, StateT.run_pure, List.cons_append]
        have hstep : Wire.byte.run (x :: (xs ++ t)) = some (x, xs ++ t) := by
          change (if x < 256 then some (x, xs ++ t) else none) = _; simp [hx]
        rw [hstep]
        simp only [Option.bind_eq_bind, Option.bind_some, ih xs t hxs (by simpa using hl)]
        rfl
  rw [hsplit, List.append_assoc]
  apply hrun 8 ((sliceBytes b).take 8) (((sliceBytes b).drop 8).take 40 ++ tail)
  · intro x hx
    have hx' := List.mem_of_mem_take hx
    simp only [sliceBytes, List.mem_map] at hx'
    obtain ⟨u, _, rfl⟩ := hx'
    exact u.hBounds
  · simp [sliceBytes]; omega

private theorem directory_reads_of_fields (b : Slice Std.U8) (hb : 48 ≤ b.val.length)
    (hmagic : (sliceBytes b).take 8 = [65, 83, 80, 73, 83, 65, 73, 82])
    (ver flg tot : ℕ) (lens : List ℕ)
    (hver : ver = (b.val[8]'(by omega)).val + 256 * (b.val[9]'(by omega)).val)
    (hflg : flg = (b.val[10]'(by omega)).val + 256 * (b.val[11]'(by omega)).val)
    (htot : tot = (b.val[12]'(by omega)).val + 256 * (b.val[13]'(by omega)).val +
      65536 * ((b.val[14]'(by omega)).val + 256 * (b.val[15]'(by omega)).val))
    (hlens : lens = List.ofFn (secLenAt b hb)) :
    Wire.Reads Wire.directory ((sliceBytes b).take 48) (ver, flg, tot, lens) := by
  intro tail
  have hbyte_take : ∀ i (hi : i < 48),
      Wire.byte.run (((sliceBytes b).drop i).take (48 - i) ++ tail) =
        some ((b.val[i]'(by omega)).val, ((sliceBytes b).drop (i + 1)).take (48 - (i + 1)) ++ tail) := by
    intro i hi
    have hcons : ((sliceBytes b).drop i).take (48 - i) =
        (b.val[i]'(by omega)).val :: ((sliceBytes b).drop (i + 1)).take (48 - (i + 1)) := by
      have h1 := drop_cons_of_lt (sliceBytes b) (by simp [sliceBytes]; omega : i < (sliceBytes b).length)
      rw [h1]
      have hsub : 48 - i = (48 - (i + 1)) + 1 := by omega
      rw [hsub, List.take_succ_cons]
      simp [sliceBytes]
    rw [hcons, List.cons_append]
    have hlt : (b.val[i]'(by omega)).val < 256 := (b.val[i]'(by omega)).hBounds
    change (if _ < 256 then some _ else none) = _; simp [hlt]
  have hword_take : ∀ i (hi : i + 2 ≤ 48),
      Wire.word.run (((sliceBytes b).drop i).take (48 - i) ++ tail) =
        some ((b.val[i]'(by omega)).val + 256 * (b.val[i + 1]'(by omega)).val,
              ((sliceBytes b).drop (i + 2)).take (48 - (i + 2)) ++ tail) := by
    intro i hi
    simp only [Wire.word, StateT.run_bind, StateT.run_pure]
    rw [hbyte_take i (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hbyte_take (i + 1) (by omega)]
    rfl
  have hlong_take : ∀ i (hi : i + 4 ≤ 48),
      Wire.long.run (((sliceBytes b).drop i).take (48 - i) ++ tail) =
        some ((b.val[i]'(by omega)).val + 256 * (b.val[i + 1]'(by omega)).val +
              65536 * ((b.val[i + 2]'(by omega)).val + 256 * (b.val[i + 3]'(by omega)).val),
              ((sliceBytes b).drop (i + 4)).take (48 - (i + 4)) ++ tail) := by
    intro i hi
    simp only [Wire.long, StateT.run_bind, StateT.run_pure]
    rw [hword_take i (by omega)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hword_take (i + 2) (by omega)]
    rfl
  have hmany8 : (Wire.many Wire.long 8).run (((sliceBytes b).drop 16).take 32 ++ tail) =
      some (lens, tail) := by
    subst hlens
    have h16 := hlong_take 16 (by omega); have h20 := hlong_take 20 (by omega)
    have h24 := hlong_take 24 (by omega); have h28 := hlong_take 28 (by omega)
    have h32 := hlong_take 32 (by omega); have h36 := hlong_take 36 (by omega)
    have h40 := hlong_take 40 (by omega); have h44 := hlong_take 44 (by omega)
    simp only [Nat.reduceSub] at h16 h20 h24 h28 h32 h36 h40 h44
    simp only [Wire.many, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind,
      h16, h20, h24, h28, h32, h36, h40, h44, Option.bind_some, Option.pure_def,
      List.take_zero, List.nil_append]
    rfl
  unfold Wire.directory
  have h8 := hword_take 8 (by omega)
  have h10 := hword_take 10 (by omega)
  have h12 := hlong_take 12 (by omega)
  simp only [Nat.reduceSub] at h8 h10 h12
  simp only [StateT.run_bind, StateT.run_pure, Option.bind_eq_bind,
    many_byte_8_run b (by omega) tail, hmagic, beq_self_eq_true, guard, ↓reduceIte,
    Option.bind_some, Option.pure_def, h8, h10, h12, hmany8, hver, hflg, htot]

private theorem prefix_bytes_eq : format.PREFIX_BYTES = Result.ok 48#usize := by
  unfold format.PREFIX_BYTES format.HEADER_BYTES format.DIRECTORY_BYTES
  have hspec := UScalar.add_spec (x := 16#usize) (y := 32#usize) (by scalar_tac)
  cases h : (16#usize + 32#usize : Result Std.Usize) with
  | ret z =>
    rw [h] at hspec
    change Result.ok z = Result.ok 48#usize
    change Result.ok z ⦃ _ ⦄ at hspec
    rw [Aeneas.Std.WP.spec_ok] at hspec
    congr 1; apply UScalar.eq_of_val_eq; scalar_tac
  | vis e k =>
    rw [h] at hspec
    exact ((Aeneas.Std.WP.spec_vis e k).mp hspec).elim
  | div =>
    rw [h] at hspec
    exact (Aeneas.Std.WP.spec_div.mp hspec).elim

private theorem version_vals :
    format.VERSION_1 = 1#u16 ∧ format.VERSION_2 = 2#u16 := by
  unfold format.VERSION_1 format.VERSION_2; exact ⟨rfl, rfl⟩

/-- **First-slice decoder theorem (soundness direction)**:
Whenever the Aeneas-translated Rust header decoder `air.view_header` accepts a byte slice `b`
with `hv`, the 48-byte prefix is accepted by Lean's `Wire.directory` with the exact same
`(version, flags, total, sec_len)`, the version/flags pair passes `valid_v2_flags` (or is v1
with zero flags), and the section offsets partition `[48, b.length)`. -/
theorem view_header_refines_directory (b : Slice Std.U8) (hv : air.HeaderView)
    (hok : air.view_header b = Result.ok (core.result.Result.Ok hv)) :
    48 ≤ b.val.length ∧ b.val.length ≤ 65536 ∧
    hv.total.val = b.val.length ∧
    ((hv.version.val = 1 ∧ hv.flags.val = 0) ∨
     (hv.version.val = 2 ∧ validV2FlagsNat hv.flags.val)) ∧
    Wire.Reads Wire.directory ((sliceBytes b).take 48)
      (hv.version.val, hv.flags.val, hv.total.val, hv.sec_len.val.map UScalar.val) ∧
    48 + (hv.sec_len.val.map UScalar.val).sum = b.val.length ∧
    ∀ j : Fin 8,
      (hv.sec_start.val[j.val]'(by rw [array8_len]; exact j.isLt)).val =
        48 + ((hv.sec_len.val.take j.val).map UScalar.val).sum := by
  unfold air.view_header at hok
  rw [prefix_bytes_eq] at hok
  simp only [bind_ok] at hok
  by_cases hlt48 : Slice.len b < 48#usize
  · simp [hlt48] at hok
  have hb48 : 48 ≤ b.val.length := by
    have : ¬(Slice.len b < 48#usize) := hlt48
    scalar_tac
  simp only [hlt48, ↓reduceIte] at hok
  obtain ⟨mres, hmres, hmiff⟩ := magic_loop_spec b (by omega) 8 0#usize true (by scalar_tac)
  rw [hmres] at hok
  simp only [bind_ok] at hok
  cases mres with
  | false => simp at hok
  | true =>
    simp only [↓reduceIte] at hok
    have hmagic_all := (hmiff.mp rfl).2
    have hmagic : (sliceBytes b).take 8 = [65, 83, 80, 73, 83, 65, 73, 82] :=
      (magic_bytes_eq b (by omega)).mp (fun j hj _ => hmagic_all j hj (by scalar_tac))
    obtain ⟨ver, hver, hver_val⟩ := rd_u16_spec b 8#usize (by scalar_tac)
    rw [hver] at hok
    simp only [bind_ok] at hok
    obtain ⟨flg, hflg, hflg_val⟩ := rd_u16_spec b 10#usize (by scalar_tac)
    obtain ⟨tot32, htot32, htot32_val⟩ := rd_u32_spec b 12#usize (by scalar_tac)
    obtain ⟨vf, hvf, hvf_iff⟩ := valid_v2_flags_spec flg
    have hcopies := loop_copies_eq
    have finish_branch :
        ∀ (hvf_case : (ver.val = 1 ∧ flg.val = 0) ∨ (ver.val = 2 ∧ validV2FlagsNat flg.val)),
        (do
         let i2 ← format.rd_u32 b 12#usize
         let total ← lift (UScalar.cast .Usize i2)
         let i3 := Slice.len b
         if total != i3 then ok (core.result.Result.Err air.Error.TotalLen)
         else if total > format.MAX_TOTAL_LEN then ok (core.result.Result.Err air.Error.TotalLen)
         else
           let sec_start := Array.repeat 8#usize 0#usize
           let sec_len := Array.repeat 8#usize 0#usize
           let (sec_start1, sec_len1, «at», sec_ok) ←
             air.view_header_loop1 b sec_start sec_len 48#usize 0#usize true
           if sec_ok then
             let i4 := Slice.len b
             if «at» != i4 then ok (core.result.Result.Err air.Error.Length)
             else ok (core.result.Result.Ok { version := ver, flags := flg, total, sec_start := sec_start1, sec_len := sec_len1 })
           else ok (core.result.Result.Err air.Error.Length)) =
        Result.ok (core.result.Result.Ok hv) →
        48 ≤ b.val.length ∧ b.val.length ≤ 65536 ∧
        hv.total.val = b.val.length ∧
        ((hv.version.val = 1 ∧ hv.flags.val = 0) ∨
         (hv.version.val = 2 ∧ validV2FlagsNat hv.flags.val)) ∧
        Wire.Reads Wire.directory ((sliceBytes b).take 48)
          (hv.version.val, hv.flags.val, hv.total.val, hv.sec_len.val.map UScalar.val) ∧
        48 + (hv.sec_len.val.map UScalar.val).sum = b.val.length ∧
        ∀ j : Fin 8,
          (hv.sec_start.val[j.val]'(by rw [array8_len]; exact j.isLt)).val =
            48 + ((hv.sec_len.val.take j.val).map UScalar.val).sum := by
      intro hvf_case hbr
      rw [htot32] at hbr
      simp only [bind_ok, lift] at hbr
      set totU : Std.Usize := UScalar.cast .Usize tot32
      have htotU : totU.val = tot32.val := cast_u32_usize_val tot32
      by_cases hne_tot : (totU != Slice.len b) = true
      · simp only [hne_tot, ↓reduceIte, Result.ok.injEq] at hbr; cases hbr
      have hne_tot_f : (totU != Slice.len b) = false := Bool.eq_false_iff.mpr hne_tot
      have heq_tot : totU.val = b.val.length := by
        have : totU = Slice.len b := by
          by_contra hne; exact hne_tot (bne_iff_ne.mpr hne)
        simpa [Slice.len] using congrArg UScalar.val this
      simp only [hne_tot_f, Bool.false_eq_true, ↓reduceIte] at hbr
      by_cases hgt_max : totU > format.MAX_TOTAL_LEN
      · simp only [hgt_max, ↓reduceIte, Result.ok.injEq] at hbr; cases hbr
      have hble : b.val.length ≤ 65536 := by
        have : ¬(totU > format.MAX_TOTAL_LEN) := hgt_max
        simp only [format.MAX_TOTAL_LEN] at this
        scalar_tac
      simp only [hgt_max, ↓reduceIte] at hbr
      obtain ⟨ss', sl', pos', ok', hloop, hout, _⟩ :=
        dir_loop_spec b hb48 hble 8 (Array.repeat 8#usize 0#usize) (Array.repeat 8#usize 0#usize)
          48#usize 0#usize true (by scalar_tac) (by scalar_tac) (fun _ j hj => by scalar_tac)
          (fun _ => by change (48#usize).val = 48 + ((List.take 0 _).map UScalar.val).sum; simp)
      rw [hloop, bind_ok] at hbr
      change (if ok' = true then
          if (pos' != Slice.len b) = true then ok (core.result.Result.Err air.Error.Length)
          else ok (core.result.Result.Ok
            { version := ver, flags := flg, total := totU, sec_start := ss', sec_len := sl' })
        else ok (core.result.Result.Err air.Error.Length)) = Result.ok (core.result.Result.Ok hv) at hbr
      cases ok' with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbr; cases hbr
      | true =>
        simp only [↓reduceIte] at hbr
        by_cases hne_pos : (pos' != Slice.len b) = true
        · simp only [hne_pos, ↓reduceIte, Result.ok.injEq] at hbr; cases hbr
        have hne_pos_f : (pos' != Slice.len b) = false := Bool.eq_false_iff.mpr hne_pos
        have hpos_eq : pos'.val = b.val.length := by
          have : pos' = Slice.len b := by
            by_contra hne; exact hne_pos (bne_iff_ne.mpr hne)
          simpa [Slice.len] using congrArg UScalar.val this
        simp only [hne_pos_f, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
          core.result.Result.Ok.injEq] at hbr
        subst hbr
        obtain ⟨hsum, _, hfields⟩ := hout rfl
        have hlist : sl'.val.map UScalar.val = List.ofFn (secLenAt b hb48) := by
          apply List.ext_getElem
          · simp [array8_len]
          · intro i hi1 hi2
            simp only [List.getElem_map, List.getElem_ofFn]
            exact (hfields ⟨i, by simpa using hi2⟩).1
        refine ⟨hb48, hble, heq_tot, hvf_case, ?_, by dsimp only; omega, fun j => (hfields j).2⟩
        exact directory_reads_of_fields b hb48 hmagic ver.val flg.val totU.val (sl'.val.map UScalar.val)
          (by simpa using hver_val) (by simpa using hflg_val) (by simpa [htotU] using htot32_val) hlist
    have hv1_def := version_vals.1
    have hv2_def := version_vals.2
    by_cases hv1 : (ver != format.VERSION_1) = true
    · simp only [hv1, ↓reduceIte] at hok
      by_cases hv2 : (ver != format.VERSION_2) = true
      · simp only [hv2, ↓reduceIte, Result.ok.injEq] at hok; cases hok
      have hver2 : ver = format.VERSION_2 := by
        by_contra hne; exact hv2 (bne_iff_ne.mpr hne)
      have hver2_val : ver.val = 2 := by rw [hver2, hv2_def]; rfl
      have hnot1 : ¬(ver = format.VERSION_1) := by rw [hver2, hv1_def, hv2_def]; decide
      have hv2_f : (ver != format.VERSION_2) = false := by simp [hver2]
      simp only [hv2_f, Bool.false_eq_true, ↓reduceIte, hflg, bind_ok, if_neg hnot1, if_pos hver2, hvf] at hok
      cases vf with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hok; cases hok
      | true =>
        simp only [↓reduceIte, hcopies.2.2.2.2.2.2] at hok
        exact finish_branch (Or.inr ⟨hver2_val, hvf_iff.mp rfl⟩) hok
    · have hver1 : ver = format.VERSION_1 := by
        by_contra hne; exact hv1 (bne_iff_ne.mpr hne)
      have hv1_f : (ver != format.VERSION_1) = false := by simp [hver1]
      have hver1_val : ver.val = 1 := by rw [hver1, hv1_def]; rfl
      have hnot2 : ¬(ver = format.VERSION_2) := by rw [hver1, hv1_def, hv2_def]; decide
      simp only [hv1_f, Bool.false_eq_true, ↓reduceIte, hflg, bind_ok, if_pos hver1, if_neg hnot2] at hok
      by_cases hfz : (flg != 0#u16) = true
      · simp only [hfz, ↓reduceIte, Result.ok.injEq] at hok; cases hok
      have hflg0_eq : flg = 0#u16 := by
        by_contra hne; exact hfz (bne_iff_ne.mpr hne)
      have hfz_f : (flg != 0#u16) = false := by simp [hflg0_eq]
      have hflg0 : flg.val = 0 := by rw [hflg0_eq]; rfl
      simp only [hfz_f, Bool.false_eq_true, ↓reduceIte, hcopies.2.2.2.2.1] at hok
      exact finish_branch (Or.inl ⟨hver1_val, hflg0⟩) hok

/-- **First-slice decoder theorem (completeness direction from `Wire.Decodes` + `Registered`)**:
For any byte slice `b` (`b.length ≤ 65536`) that decodes to a registered description `d`
(`Wire.Decodes (sliceBytes b) d` and `Registered d`), the translated Rust header decoder
`air.view_header b` succeeds and returns the exact version, flags (`Wire.flagWord d`),
total length, and 8 section lengths of `d`. -/
theorem view_header_of_decodes_registered (b : Slice Std.U8) (d : Description)
    (hdec : Wire.Decodes (sliceBytes b) d) (hreg : Registered d) (hble : b.val.length ≤ 65536) :
    ∃ hv, air.view_header b = Result.ok (core.result.Result.Ok hv) ∧
      hv.version.val = d.version ∧
      hv.flags.val = Wire.flagWord d ∧
      hv.total.val = b.val.length ∧
      48 + (hv.sec_len.val.map UScalar.val).sum = b.val.length := by
  obtain ⟨v, sa, sb, sc, sf, sg, sh, t, hbytes, hsecs, _, hdir, _⟩ := hdec
  have hdir_nil := hdir []
  rw [List.append_nil] at hdir_nil
  have hlen_byte : ∀ {xs x r}, Wire.byte.run xs = some (x, r) → xs.length = r.length + 1 := by
    intro xs x r h
    cases xs with
    | nil => cases h
    | cons y ys =>
      change (if y < 256 then some (y, ys) else none) = some (x, r) at h
      split_ifs at h with hy
      · cases h; simp
  have hlen_word : ∀ {xs x r}, Wire.word.run xs = some (x, r) → xs.length = r.length + 2 := by
    intro xs x r h
    simp only [Wire.word, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind] at h
    cases h1 : Wire.byte.run xs with | none => simp [h1] at h | some p1 =>
      rw [h1] at h; simp only [Option.bind_some] at h
      cases h2 : Wire.byte.run p1.2 with | none => simp [h2] at h | some p2 =>
        rw [h2] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        have := hlen_byte h1; have := hlen_byte h2; rw [← h.2]; omega
  have hlen_long : ∀ {xs x r}, Wire.long.run xs = some (x, r) → xs.length = r.length + 4 := by
    intro xs x r h
    simp only [Wire.long, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind] at h
    cases h1 : Wire.word.run xs with | none => simp [h1] at h | some p1 =>
      rw [h1] at h; simp only [Option.bind_some] at h
      cases h2 : Wire.word.run p1.2 with | none => simp [h2] at h | some p2 =>
        rw [h2] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        have := hlen_word h1; have := hlen_word h2; rw [← h.2]; omega
  have hlen_many : ∀ {α} {p : Wire.Reader α} {step : ℕ},
      (∀ {xs x r}, p.run xs = some (x, r) → xs.length = r.length + step) →
      ∀ n {xs ys r}, (Wire.many p n).run xs = some (ys, r) → xs.length = r.length + n * step := by
    intro α p step hp n
    induction n with
    | zero =>
      intro xs ys r h
      simp only [Wire.many, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]; omega
    | succ n ih =>
      intro xs ys r h
      simp only [Wire.many, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind] at h
      cases h1 : p.run xs with | none => simp [h1] at h | some p1 =>
        rw [h1] at h; simp only [Option.bind_some] at h
        cases h2 : (Wire.many p n).run p1.2 with | none => simp [h2] at h | some p2 =>
          rw [h2] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          have := hp h1; have := ih h2; rw [← h.2]; ring_nf; omega
  have hhdr_len : v.header.length = 48 := by
    unfold Wire.directory at hdir_nil
    simp only [StateT.run_bind, StateT.run_pure, Option.bind_eq_bind] at hdir_nil
    cases h1 : (Wire.many Wire.byte 8).run v.header with | none => simp [h1] at hdir_nil | some p1 =>
      rw [h1] at hdir_nil; simp only [Option.bind_some] at hdir_nil
      by_cases hg : (p1.1 == [65, 83, 80, 73, 83, 65, 73, 82]) = true
      · simp only [hg, guard, ↓reduceIte, StateT.run_pure, Option.pure_def, Option.bind_some] at hdir_nil
        cases h2 : Wire.word.run p1.2 with | none => simp [h2] at hdir_nil | some p2 =>
          rw [h2] at hdir_nil; simp only [Option.bind_some] at hdir_nil
          cases h3 : Wire.word.run p2.2 with | none => simp [h3] at hdir_nil | some p3 =>
            rw [h3] at hdir_nil; simp only [Option.bind_some] at hdir_nil
            cases h4 : Wire.long.run p3.2 with | none => simp [h4] at hdir_nil | some p4 =>
              rw [h4] at hdir_nil; simp only [Option.bind_some] at hdir_nil
              cases h5 : (Wire.many Wire.long 8).run p4.2 with | none => simp [h5] at hdir_nil | some p5 =>
                rw [h5] at hdir_nil
                simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hdir_nil
                have e1 := hlen_many hlen_byte 8 h1
                have e2 := hlen_word h2
                have e3 := hlen_word h3
                have e4 := hlen_long h4
                have e5 := hlen_many hlen_long 8 h5
                have er : p5.2.length = 0 := by rw [hdir_nil.2]; rfl
                omega
      · simp [hg, guard] at hdir_nil
  have htake48 : (sliceBytes b).take 48 = v.header := by
    rw [hbytes]
    simp only [Wire.Parts.bytes, List.append_assoc]
    rw [List.take_left' hhdr_len]
  have hb48 : 48 ≤ b.val.length := by
    have : v.header.length ≤ (sliceBytes b).length := by
      rw [hbytes]; simp [Wire.Parts.bytes]
    simpa [hhdr_len] using this
  have hdir_b := hdir []
  rw [List.append_nil, ← htake48] at hdir_b
  have hmagic : (sliceBytes b).take 8 = [65, 83, 80, 73, 83, 65, 73, 82] := by
    have hdir_b' := hdir_b
    rw [← List.append_nil ((sliceBytes b).take 48)] at hdir_b'
    unfold Wire.directory at hdir_b'
    simp only [StateT.run_bind, StateT.run_pure, Option.bind_eq_bind,
      many_byte_8_run b (by omega) [], Option.bind_some] at hdir_b'
    by_cases hg : ((sliceBytes b).take 8 == [65, 83, 80, 73, 83, 65, 73, 82]) = true
    · exact beq_iff_eq.mp hg
    · simp only [hg, guard, ↓reduceIte] at hdir_b'
      cases hdir_b'
  set lens_b : List ℕ := List.ofFn (secLenAt b hb48)
  have hdir_det := directory_reads_of_fields b hb48 hmagic
    ((b.val[8]'(by omega)).val + 256 * (b.val[9]'(by omega)).val)
    ((b.val[10]'(by omega)).val + 256 * (b.val[11]'(by omega)).val)
    ((b.val[12]'(by omega)).val + 256 * (b.val[13]'(by omega)).val +
      65536 * ((b.val[14]'(by omega)).val + 256 * (b.val[15]'(by omega)).val))
    lens_b rfl rfl rfl rfl []
  rw [List.append_nil, hdir_b] at hdir_det
  simp only [Option.some.injEq, Prod.mk.injEq] at hdir_det
  obtain ⟨⟨hver_eq, hflg_eq, htot_eq, hlens_eq⟩, _⟩ := hdir_det
  have hfmt : formatOk d = true := by
    have hv := hreg.1
    simp only [validOk, Bool.and_eq_true] at hv
    exact hv.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hvf_d := formatOk_flags_agree hfmt
  have hsum_lens : 48 + lens_b.sum = b.val.length := by
    rw [← hlens_eq]
    have hlen_b : (sliceBytes b).length = b.val.length := sliceBytes_length b
    rw [← hlen_b, hbytes, Wire.Parts.bytes, hsecs]
    simp [hhdr_len]; omega
  obtain ⟨mres, hmres, hmiff⟩ := magic_loop_spec b (by omega) 8 0#usize true (by scalar_tac)
  have hmtrue : mres = true :=
    hmiff.mpr ⟨rfl, fun j hj _ => (magic_bytes_eq b (by omega)).mpr hmagic j hj (Nat.zero_le _)⟩
  subst hmtrue
  obtain ⟨ver, hver, hver_val⟩ := rd_u16_spec b 8#usize (by scalar_tac)
  obtain ⟨flg, hflg, hflg_val⟩ := rd_u16_spec b 10#usize (by scalar_tac)
  obtain ⟨tot32, htot32, htot32_val⟩ := rd_u32_spec b 12#usize (by scalar_tac)
  obtain ⟨vf, hvf, hvf_iff⟩ := valid_v2_flags_spec flg
  have hver_d : ver.val = d.version := by simpa [← hver_eq] using hver_val
  have hflg_d : flg.val = Wire.flagWord d := by simpa [← hflg_eq] using hflg_val
  have htot_b : tot32.val = b.val.length := by
    have : (sliceBytes b).length = b.val.length := sliceBytes_length b
    simpa [← htot_eq, this] using htot32_val
  set totU : Std.Usize := UScalar.cast .Usize tot32
  have htotU : totU.val = b.val.length := by rw [cast_u32_usize_val, htot_b]
  have hne_tot : (totU != Slice.len b) = false := by
    have heq : totU = Slice.len b := UScalar.eq_of_val_eq (by simpa [Slice.len] using htotU)
    simp [heq]
  have hgt_max : ¬(totU > format.MAX_TOTAL_LEN) := by
    simp only [format.MAX_TOTAL_LEN]; scalar_tac
  obtain ⟨ss', sl', pos', ok', hloop, hout, hcomp⟩ :=
    dir_loop_spec b hb48 hble 8 (Array.repeat 8#usize 0#usize) (Array.repeat 8#usize 0#usize)
      48#usize 0#usize true (by scalar_tac) (by scalar_tac) (fun _ j hj => by scalar_tac)
      (fun _ => by change (48#usize).val = 48 + ((List.take 0 _).map UScalar.val).sum; simp)
  have hok_true : ok' = true := by
    apply hcomp rfl
    · intro j _
      have hmem : secLenAt b hb48 j ∈ lens_b := by
        simp only [lens_b, List.mem_ofFn]; exact ⟨j, rfl⟩
      have hle := List.le_sum_of_mem hmem
      omega
    · have hsum_eq : secLenSum b hb48 (0#usize).val 8 = lens_b.sum := by
        change secLenSum b hb48 0 8 = lens_b.sum
        simp only [secLenSum, lens_b, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
          Nat.zero_add, Nat.add_zero]
        rfl
      have hpos48 : (48#usize).val = 48 := rfl
      omega
  subst hok_true
  obtain ⟨hpos_sum, _, hfields⟩ := hout rfl
  have hsl_eq : sl'.val.map UScalar.val = lens_b := by
    apply List.ext_getElem
    · simp [lens_b]
    · intro i hi1 hi2
      simp only [List.getElem_map, lens_b, List.getElem_ofFn]
      exact (hfields ⟨i, by simpa [lens_b] using hi2⟩).1
  have hpos_b : pos'.val = b.val.length := by rw [hpos_sum, hsl_eq, hsum_lens]
  have hne_pos : (pos' != Slice.len b) = false := by
    have heq : pos' = Slice.len b := UScalar.eq_of_val_eq (by simpa [Slice.len] using hpos_b)
    simp [heq]
  have hcopies := loop_copies_eq
  have hlt48 : ¬(Slice.len b < 48#usize) := by scalar_tac
  have hv1_def := version_vals.1
  have hv2_def := version_vals.2
  dsimp only [totU] at hne_tot hgt_max
  refine ⟨⟨ver, flg, totU, ss', sl'⟩, ?_, hver_d, hflg_d, htotU, by rw [hsl_eq, hsum_lens]⟩
  unfold air.view_header
  rw [prefix_bytes_eq, bind_ok]
  simp only [hlt48, ↓reduceIte, hmres, bind_ok, hver]
  rcases hvf_d with ⟨hv1_d, hf0_d⟩ | ⟨hv2_d, hvf2_d⟩
  · have hv1_eq : ver = format.VERSION_1 := UScalar.eq_of_val_eq (by rw [hver_d, hv1_d, hv1_def]; rfl)
    have hv1_f : (ver != format.VERSION_1) = false := by simp [hv1_eq]
    have hnot2 : ¬(ver = format.VERSION_2) := by rw [hv1_eq, hv1_def, hv2_def]; decide
    have hf0_eq : flg = 0#u16 := UScalar.eq_of_val_eq (by rw [hflg_d, hf0_d]; rfl)
    have hnf0 : (flg != 0#u16) = false := by simp [hf0_eq]
    rw [if_neg (by simp [hv1_f]), hflg, bind_ok, if_pos hv1_eq, if_neg (by simp [hnf0]), if_neg hnot2,
      htot32, bind_ok, lift, bind_ok, if_neg (by simp [hne_tot]), if_neg hgt_max,
      hcopies.2.2.2.2.1, hloop, bind_ok]
    change (if (pos' != Slice.len b) = true then _ else _) = _
    rw [if_neg (by simp [hne_pos])]
  · have hv2_eq : ver = format.VERSION_2 := UScalar.eq_of_val_eq (by rw [hver_d, hv2_d, hv2_def]; rfl)
    have hne1 : (ver != format.VERSION_1) = true := by rw [hv2_eq, hv1_def, hv2_def]; decide
    have hnot1 : ¬(ver = format.VERSION_1) := by rw [hv2_eq, hv1_def, hv2_def]; decide
    have hv2_f : (ver != format.VERSION_2) = false := by simp [hv2_eq]
    have hvf_true : vf = true := hvf_iff.mpr (by rwa [hflg_d])
    subst hvf_true
    rw [if_pos hne1, if_neg (by simp [hv2_f]), hflg, bind_ok, if_neg hnot1, if_pos hv2_eq,
      hvf, bind_ok, if_pos rfl, htot32, bind_ok, lift, bind_ok, if_neg (by simp [hne_tot]),
      if_neg hgt_max, hcopies.2.1, hloop, bind_ok]
    change (if (pos' != Slice.len b) = true then _ else _) = _
    rw [if_neg (by simp [hne_pos])]

#print axioms valid_v2_flags_spec
#print axioms formatOk_flags_agree
#print axioms view_header_refines_directory
#print axioms view_header_of_decodes_registered

end StarkGen.Translate.Header
