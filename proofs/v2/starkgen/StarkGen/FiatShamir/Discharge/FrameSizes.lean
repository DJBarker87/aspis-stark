import StarkGen.FiatShamir.Discharge.FramePayload

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem slice_length {x : Bytes} {n k : ℕ} (h : k+n ≤ x.length) :
    (slice x k n).length = n := by simp [slice,Nat.le_sub_of_add_le' h]

theorem frame_sizes {d : Description} {l : Layout} {x magic : Bytes}
    (hl : layout d = some l) (scan : parseAndScan d magic l x = some ()) :
    d.protocol.oodMaxAttempts ≤ 255 ∧
    openShape d 30 = some (slice x l.ood (l.inactive-l.ood)).length ∧
    openShape d 31 = some (slice x l.inactive 40).length ∧
    openShape d 32 = some (slice x l.round0 240).length ∧
    openShape d 33 = some (slice x l.foldedRoot 272).length ∧
    openShape d 34 = some (slice x l.finalMsg (l.openings-l.finalMsg)).length ∧
    (slice x l.foldedRoot 272).drop 32 = slice x l.round1 240 ∧
    digest (slice x l.foldedRoot 272) 0 = digest x l.foldedRoot ∧
    (slice x l.certificate (l.geometry-l.certificate)).length = 80*(d.shape.n-4) := by
  have len : x.length = l.proofBytes := by
    by_contra bad
    simp [parseAndScan,guard,bad] at scan
  have bounds : d.protocol.oodMaxAttempts ≤ 255 ∧
      l.inactive = l.ood+20*d.protocol.oodPoints*d.shape.nCols ∧
      l.round0 = l.inactive+40 ∧ l.foldedRoot = l.round0+240 ∧
      l.round1 = l.foldedRoot+32 ∧ l.finalMsg = l.round1+240 ∧
      l.openings = l.finalMsg+40*2^(d.shape.n-4) ∧ l.openings ≤ l.certificate ∧
      l.geometry = l.certificate+80*(d.shape.n-4) ∧ l.geometry ≤ l.proofBytes := by
    unfold layout at hl
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hl
    obtain ⟨_,_,_,g,he⟩ := hl
    cases Option.some.inj he
    have lim : d.protocol.oodMaxAttempts ≤ 255 := by
      by_contra bad
      simp [guard,bad] at g
    exact ⟨lim,rfl,rfl,rfl,rfl,rfl,rfl,by dsimp only; omega,rfl,by dsimp only; omega⟩
  refine ⟨bounds.1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [slice_length (by omega),show l.inactive-l.ood = 20*d.protocol.oodPoints*d.shape.nCols by omega]
    rfl
  · rw [slice_length (by omega)]; rfl
  · rw [slice_length (by omega)]; rfl
  · rw [slice_length (by omega)]; rfl
  · rw [slice_length (by omega),show l.openings-l.finalMsg = 40*2^(d.shape.n-4) by omega]
    rfl
  · rw [slice,slice,List.drop_take,List.drop_drop,show l.foldedRoot+32 = l.round1 by omega]
  · rw [slice,digest_take_prefix _ (by decide),digest_drop,add_zero]
  · rw [slice_length (by omega)]
    omega

theorem final_size {cert : Bytes} {f : ℕ} (len : cert.length = 80*f) (j : Fin f) :
    (slice cert (80*j.val) 80).length = 80 := slice_length (by omega)

#print axioms slice_length
#print axioms frame_sizes
#print axioms final_size
end StarkGen.FiatShamir.Discharge.Rust
