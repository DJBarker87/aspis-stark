import StarkGen.FiatShamir.Discharge.Authenticated
import StarkGen.FiatShamir.Discharge.Acceptance

/-! The canonical scan controls the high bit of each tagged leaf at
byte 33, including the folded leaf after the two salts. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem canonical_high (xs : Bytes) (i : ℕ) (h : scanWordsCanonical xs = true)
    (len : 4*i+3 < xs.length) : xs[4*i+3].toNat < 128 := by
  simp only [scanWordsCanonical, Bool.and_eq_true] at h
  have hw : word xs (4*i) < p := of_decide_eq_true (List.all_eq_true.mp
    h.2 i (List.mem_range.mpr (by omega)))
  unfold word p at hw
  rw [List.getElem?_eq_getElem len, Option.getD_some] at hw
  omega

theorem scan_fields (d : Description) (l : Layout) (x magic : Bytes)
    (h : parseAndScan d magic l x = some ()) (j : Fin (cfgOf d).q) :
    let leaves := l.c1Leaf + l.c2Leaf
    let pos := l.openings + j.val*l.opening
    x.length = l.proofBytes ∧ scanWordsCanonical (slice x pos leaves) = true ∧
      scanWordsCanonical (slice x (pos+leaves+64) 160) = true := by
  unfold parseAndScan at h
  obtain ⟨⟨_,len⟩,h⟩ := guarded h
  have loop := (guarded (guarded (guarded h).2).2).2
  refine ⟨len,?_⟩
  have mem : j.val ∈ List.range d.protocol.queries := List.mem_range.mpr j.isLt
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at loop
  obtain ⟨⟨⟩,loop,_⟩ := loop
  generalize List.range d.protocol.queries = is at loop mem
  clear h
  induction is with
  | nil => contradiction
  | cons i is ih =>
    rw [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨v,hv,loop⟩ := loop
    obtain ⟨h₁,hv⟩ := guarded hv
    obtain ⟨h₂,hv⟩ := guarded hv
    rcases List.mem_cons.mp mem with e|m
    · subst i
      exact ⟨h₁,h₂⟩
    · cases Option.some.inj hv
      exact ih loop m

theorem layout_extent (d : Description) (l : Layout) (hl : layout d = some l) :
    l.c1Leaf = 16*d.shape.nBase + 80*d.shape.nC1 ∧ l.c2Leaf = 80*d.shape.nC2 ∧
    l.opening = l.c1Leaf+l.c2Leaf+256 ∧
    l.openings+d.protocol.queries*l.opening ≤ l.proofBytes := by
  unfold layout at hl
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
  obtain ⟨_,_,_,_,he⟩ := hl
  cases Option.some.inj he
  dsimp only
  omega

#print axioms canonical_high
#print axioms scan_fields
#print axioms layout_extent
end StarkGen.FiatShamir.Discharge.Rust
