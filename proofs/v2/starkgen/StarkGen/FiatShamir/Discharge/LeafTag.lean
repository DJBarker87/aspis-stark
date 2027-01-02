import StarkGen.FiatShamir.Discharge.Canonical

/-! Byte 33 of a leaf is the high byte of the eighth word of its fibre.
The C2 slice follows the C1 slice. The folded slice follows both salts. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem high_slice (x : Bytes) (pos n j : ℕ) (h : scanWordsCanonical (slice x pos n) = true)
    (size : pos+n ≤ x.length) (fit : j+31 < n) (align : j%4 = 0) :
    (x[pos+j+31]?.getD 255).toNat < 128 := by
  have len : (slice x pos n).length = n := by
    simp [slice, Nat.le_sub_of_add_le' size]
  have hi := canonical_high _ (j/4+7) h (by omega)
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [slice, List.getElem_take, List.getElem_drop] at hi
  convert hi using 2
  congr 1
  omega

theorem tagged_high (tag : UInt8) (x y : Bytes) (n : ℕ) (hx : 31 < x.length)
    (hi : (x[31]?.getD 255).toNat < 128) (len : x.length+y.length = n) :
    let s := [16,tag] ++ x ++ y
    s.length = 2+n ∧ s.take 2 = [16,tag] ∧ (s[33]?.getD 255).toNat < 128 := by
  rw [List.append_assoc]
  dsimp only
  refine ⟨by simp [len]; omega,rfl,?_⟩
  change ((x ++ y)[31]?.getD 255).toNat < 128
  rwa [List.getElem?_append_left hx]

theorem tagged (d : Description) (l : Layout) (x : Bytes) (pos k : ℕ)
    (a : l.c1Leaf = 16*d.shape.nBase + 80*d.shape.nC1) (b : l.c2Leaf = 80*d.shape.nC2)
    (large : 32 ≤ l.c1Leaf ∧ 32 ≤ l.c2Leaf)
    (stride : l.opening = l.c1Leaf+l.c2Leaf+256)
    (size : pos+l.opening ≤ x.length)
    (first : scanWordsCanonical (slice x pos (l.c1Leaf+l.c2Leaf)) = true)
    (folded : scanWordsCanonical (slice x (pos+(l.c1Leaf+l.c2Leaf)+64) 160) = true) :
    leaf d (leafInput l k (slice x pos l.opening)) := by
  let q := slice x pos l.opening
  have len : q.length = l.opening := by simp [q,slice,Nat.le_sub_of_add_le' size]
  have atQ (i : ℕ) (hi : i < l.opening) : q[i]? = x[pos+i]? := by
    simp [q,slice,hi]
  have atSlice (i n : ℕ) (hn : 31 < n) : (slice q i n)[31]? = q[i+31]? := by
    simp [slice,hn]
  have slen (i n : ℕ) (hn : i+n ≤ l.opening) : (slice q i n).length = n := by
    simp [slice,len,Nat.le_sub_of_add_le' hn]
  change leaf d (leafInput l k q)
  cases k with
  | zero =>
    left
    rw [leafInput]
    have ht : (q.take l.c1Leaf).length = l.c1Leaf := by
      rw [List.length_take,len,min_eq_left (by omega)]
    have hh : ((q.take l.c1Leaf)[31]?.getD 255).toNat < 128 := by
      have e : (q.take l.c1Leaf)[31]? = q[31]? := by
        simp [ show 31 < l.c1Leaf by omega]
      rw [e,atQ _ (by omega)]
      exact high_slice x pos _ 0 first (by omega) (by omega) rfl
    have h := tagged_high 113 (q.take l.c1Leaf) (slice q (l.c1Leaf+l.c2Leaf) 32)
      (l.c1Leaf+32) (by omega) hh (by rw [ht,slen _ _ (by omega)])
    exact ⟨h.1.trans (by omega),h.2⟩
  | succ k =>
    cases k with
    | zero =>
      right; left
      rw [leafInput]
      have hh : ((slice q l.c1Leaf l.c2Leaf)[31]?.getD 255).toNat < 128 := by
        rw [atSlice _ _ (by omega),atQ _ (by omega),← add_assoc]
        exact high_slice x pos _ _ first (by omega) (by omega) (by omega)
      have h := tagged_high 241 (slice q l.c1Leaf l.c2Leaf)
        (slice q (l.c1Leaf+l.c2Leaf+32) 32) (l.c2Leaf+32)
        (by rw [slen _ _ (by omega)]; omega) hh
        (by rw [slen _ _ (by omega),slen _ _ (by omega)])
      exact ⟨h.1.trans (by omega),h.2⟩
    | succ k =>
      right; right
      rw [leafInput] <;> try omega
      let offset := l.c1Leaf+l.c2Leaf+64
      have hs : (slice q offset 192).length = 192 := slen _ _ (by unfold offset; omega)
      refine ⟨by unfold offset at hs; rw [List.length_append,hs]; rfl,rfl,?_⟩
      change ((slice q offset 192)[31]?.getD 255).toNat < 128
      rw [atSlice _ _ (by decide),atQ _ (by unfold offset; omega)]
      have h := high_slice x _ _ 0 folded (by omega) (by decide) rfl
      rw [show pos+(offset+31) = pos+(l.c1Leaf+l.c2Leaf)+64+0+31 by unfold offset; omega]
      exact h

theorem canonical_leaves {d : Description} (reg : Registered d)
    {l : Layout} {magic x : Bytes} (hl : layout d = some l)
    (scan : parseAndScan d magic l x = some ()) (k : ℕ) (j : Fin (cfgOf d).q) :
    leaf d (leafAt l x k j.val) := by
  obtain ⟨a,b,stride,bound⟩ := layout_extent d l hl
  obtain ⟨len,h₁,h₂⟩ := scan_fields d l x magic scan j
  have c1 : d.shape.nC1 = 1 := by
    have h := reg.2.1
    simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at h
    tauto
  have c2 : 1 ≤ d.shape.nC2 := by
    have h := reg.1
    simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at h
    omega
  have hi : j.val < d.protocol.queries := j.isLt
  have le := Nat.mul_le_mul_right l.opening hi
  rw [Nat.succ_mul] at le
  exact tagged d l x _ k a b (by omega) stride (by omega) h₁ h₂

#print axioms high_slice
#print axioms tagged
#print axioms canonical_leaves
end StarkGen.FiatShamir.Discharge.Rust
