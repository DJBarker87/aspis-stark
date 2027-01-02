import StarkGen.Bytecode.SeededAttempt

/-! Physical positions for the three commitments and the two kinds of
transcript answer. Each tree has 2L positions including a spare at the
end. The first four draws are the four copy blocks. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

namespace Clock

def width (c l : ℕ) := c*256 + 3*l + (6*l+1024)

/-- Logical order after private counters and salts is three trees,
512 state labels, then 512 public words. Physical order starts with
C1, seed, four triples of absorb/draw/advance, C2. Subsequent pairs
reserve a state and a public word each. Unneeded positions issue no
request. The folded tree follows pair 374. -/
def place (l i : ℕ) :=
  if i < 2*l then i
  else if i < 4*l then i+13
  else if i < 6*l then i+763
  else if i < 6*l+1 then 2*l
  else if i < 6*l+9 then
    let k := i-(6*l+1)
    2*l+1+3*(k/2)+2*(k%2)
  else if i < 6*l+384 then 4*l+13+2*(i-(6*l+9))
  else if i < 6*l+512 then 6*l+763+2*(i-(6*l+384))
  else if i < 6*l+516 then 2*l+2+3*(i-(6*l+512))
  else if i < 6*l+891 then 4*l+14+2*(i-(6*l+516))
  else if i < 6*l+1019 then 6*l+764+2*(i-(6*l+891))
  else i

private theorem shape (l i : ℕ) :
    (0 ≤ i ∧ i < 2*l ∧ place l i = i) ∨
    (2*l ≤ i ∧ i < 4*l ∧ place l i = i+13) ∨
    (4*l ≤ i ∧ i < 6*l ∧ place l i = i+763) ∨
    (6*l ≤ i ∧ i < 6*l+1 ∧ place l i = 2*l) ∨
    (6*l+1 ≤ i ∧ i < 6*l+9 ∧ place l i = 2*l+1+3*((i-(6*l+1))/2)+2*((i-(6*l+1))%2)) ∨
    (6*l+9 ≤ i ∧ i < 6*l+384 ∧ place l i = 4*l+13+2*(i-(6*l+9))) ∨
    (6*l+384 ≤ i ∧ i < 6*l+512 ∧ place l i = 6*l+763+2*(i-(6*l+384))) ∨
    (6*l+512 ≤ i ∧ i < 6*l+516 ∧ place l i = 2*l+2+3*(i-(6*l+512))) ∨
    (6*l+516 ≤ i ∧ i < 6*l+891 ∧ place l i = 4*l+14+2*(i-(6*l+516))) ∨
    (6*l+891 ≤ i ∧ i < 6*l+1019 ∧ place l i = 6*l+764+2*(i-(6*l+891))) ∨
    (6*l+1019 ≤ i ∧ True ∧ place l i = i) := by
  unfold place
  by_cases h0 : i < 2*l
  · rw [ite_eq_left h0]; exact Or.inl ⟨by omega,h0,rfl⟩
  rw [ite_eq_right h0]
  apply Or.inr
  by_cases h1 : i < 4*l
  · rw [ite_eq_left h1]; exact Or.inl ⟨by omega,h1,rfl⟩
  rw [ite_eq_right h1]
  apply Or.inr
  by_cases h2 : i < 6*l
  · rw [ite_eq_left h2]; exact Or.inl ⟨by omega,h2,rfl⟩
  rw [ite_eq_right h2]
  apply Or.inr
  by_cases h3 : i < 6*l+1
  · rw [ite_eq_left h3]; exact Or.inl ⟨by omega,h3,rfl⟩
  rw [ite_eq_right h3]
  apply Or.inr
  by_cases h4 : i < 6*l+9
  · rw [ite_eq_left h4]; exact Or.inl ⟨by omega,h4,rfl⟩
  rw [ite_eq_right h4]
  apply Or.inr
  by_cases h5 : i < 6*l+384
  · rw [ite_eq_left h5]; exact Or.inl ⟨by omega,h5,rfl⟩
  rw [ite_eq_right h5]
  apply Or.inr
  by_cases h6 : i < 6*l+512
  · rw [ite_eq_left h6]; exact Or.inl ⟨by omega,h6,rfl⟩
  rw [ite_eq_right h6]
  apply Or.inr
  by_cases h7 : i < 6*l+516
  · rw [ite_eq_left h7]; exact Or.inl ⟨by omega,h7,rfl⟩
  rw [ite_eq_right h7]
  apply Or.inr
  by_cases h8 : i < 6*l+891
  · rw [ite_eq_left h8]; exact Or.inl ⟨by omega,h8,rfl⟩
  rw [ite_eq_right h8]
  apply Or.inr
  by_cases h9 : i < 6*l+1019
  · rw [ite_eq_left h9]; exact Or.inl ⟨by omega,h9,rfl⟩
  rw [ite_eq_right h9]
  apply Or.inr
  exact ⟨by omega,trivial,rfl⟩

set_option maxHeartbeats 500000 in
theorem distinct (l : ℕ) : Function.Injective (place l) := by
  intro i j e
  rcases shape l i with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases shape l j with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega

def address (c l : ℕ) (i : Fin (width c l)) : Fin (width c l) :=
  let p := c*256+3*l
  if i.val < p then i else
    ⟨p + place l (i.val-p),by
      have := i.isLt
      unfold width at this ⊢
      dsimp only [p,place]
      repeat' split
      all_goals omega⟩

def perm (c l : ℕ) : Equiv.Perm (Fin (width c l)) :=
  Equiv.ofBijective (address c l) (Finite.injective_iff_bijective.mp (by
    intro i j e
    have h := congrArg Fin.val e
    apply Fin.ext
    simp only [address] at h
    split_ifs at h <;> (try dsimp only at h) <;> try omega
    exact (by have := distinct l (Nat.add_left_cancel h); omega)))

def linear (c l : ℕ) : Words (width c l) ≃ Words (width c l) :=
  Equiv.arrowCongr (perm c l).symm (Equiv.refl _)

private theorem four {A : Type} (y : Fin 512 → A) (n p : ℕ) (bound : p+11 < n)
    (f : (i : ℕ) → i < n → A)
    (pos : ∀ i : Fin 4, y ⟨i.val,by omega⟩ = f (p+2+3*i.val) (by omega)) :
    y 0 = f (p+2) (by omega) ∧ y 1 = f (p+5) (by omega) ∧
    y 2 = f (p+8) (by omega) ∧ y 3 = f (p+11) bound :=
  ⟨pos 0,pos 1,pos 2,pos 3⟩

variable {d : Description} {b l : ℕ} (nc : cells d = number b)

def split (nc : cells d = number b) (l : ℕ) :
    Words (slots b l) ≃ Blocks d Rest × Words (labels l) :=
  (linear (number b) l).trans (Slots.rearrange nc l)

theorem fixed (x : Words (width b l)) (i : Fin (width b l)) (hi : i.val < b*256+3*l) :
    linear b l x i = x i := by
  change x (address b l i) = _
  simp only [address,ite_eq_left hi]

theorem copy (x : Words (slots b l)) :
    let p := number b*256+5*l
    let atPos := fun (i : ℕ) (hi : i < slots b l) => x ⟨i,hi⟩
    let s := (split nc l x).1.2
    s.1 = atPos (p+2) (by unfold slots; omega) ∧
    s.2.1 = atPos (p+5) (by unfold slots; omega) ∧
    s.2.2.1 = atPos (p+8) (by unfold slots; omega) ∧
    s.2.2.2.1 = atPos (p+11) (by unfold slots; omega) := by
  intro p atPos s
  let words : Words 512 := fun i => linear (number b) l x
    ⟨number b*256 + labels l + i.val,by unfold width labels; omega⟩
  have pos (i : Fin 4) :
      words ⟨i.val,by omega⟩ = atPos (p+2+3*i.val) (by unfold slots; omega) := by
    let j : Fin (width (number b) l) :=
      ⟨number b*256 + labels l + i.val,by unfold width labels; omega⟩
    change x (address (number b) l j) = _
    apply congrArg x
    apply Fin.ext
    have h : ¬j.val < number b*256+3*l := by dsimp [j,labels]; omega
    unfold address
    dsimp only
    erw [ite_eq_right h]
    have r := shape l (j.val - (number b*256+3*l))
    dsimp only [j,labels,p] at r ⊢
    omega
  have e : s = Slots.stream 508 words := rfl
  rw [e]
  have proj (y : Words 512) :
      Slots.stream 508 y = (y 0,y 1,y 2,y 3,fun i => y ⟨i.val+4,by omega⟩) := rfl
  rw [proj]
  exact four words (slots b l) p (by unfold slots; omega) atPos pos

/-- The two halves of scalar_g(32) occupy the public positions in
pairs 372 and 373. Pair 374 advances the state. -/
theorem folded (l : ℕ) (i : Fin (2*l)) :
    place l (6*l+512+376) < place l (6*l+512+377) ∧
    place l (6*l+512+377) < place l (6*l+383) ∧
    place l (6*l+383) < place l (4*l+i.val) ∧
    place l (4*l+i.val) < place l (6*l+384) := by
  have a := shape l (6*l+512+376)
  have b := shape l (6*l+512+377)
  have c := shape l (6*l+383)
  have d := shape l (4*l+i.val)
  have e := shape l (6*l+384)
  omega

/-- The only argument from which an instruction can read answers is
its strict prefix. Both opening domains and all counter lists use
the same byte address space. -/
abbrev Code (m : ℕ) := (i : Fin m) → (Fin i.val → Digest) → Option Bytes

def run (c l : ℕ) (ops : Code (width c l)) : Lazy.Program Bytes radix (width c l) where
  input i w := if i.val < c*256+3*l then none
    else ops i (fun j => w ⟨j.val,lt_trans j.isLt i.isLt⟩)
  causal i x y h := by
    split
    · rfl
    exact congrArg (ops i) (funext fun j => h _ j.isLt)

def opening (domain : Bytes) (variant : ℕ) (w : Digest) := domain ++ [variant] ++ word w
def advance (w : Digest) (counters : Bytes) := word w ++ [2] ++ counters

theorem lengths (domain counters : Bytes) (variant : ℕ) (w : Digest) :
    (opening domain variant w).length = domain.length + 33 ∧
    (advance w counters).length = 33 + counters.length := by
  simp [opening,advance,word]; omega

#print axioms perm
#print axioms copy
#print axioms folded
#print axioms run
#print axioms lengths
end Clock
end StarkGen.Zk.Prefix.Seeded
