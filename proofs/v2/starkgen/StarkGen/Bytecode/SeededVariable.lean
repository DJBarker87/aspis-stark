import StarkGen.Bytecode.SeededBasis

/-! Reserve r transcript pairs before the folded tree and t after it.
Each pair can produce a private state and a public challenge. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
def width (r t c l : ℕ) := c*256 + 3*l + (6*l+13+2*r+2*t)


def place (r t l i : ℕ) :=
  if i < 2*l then i
  else if i < 4*l then i+13
  else if i < 6*l then i+13+2*r
  else if i < 6*l+1 then 2*l
  else if i < 6*l+9 then
    let k := i-(6*l+1)
    2*l+1+3*(k/2)+2*(k%2)
  else if i < 6*l+9+r then 4*l+13+2*(i-(6*l+9))
  else if i < 6*l+9+r+t then 6*l+13+2*r+2*(i-(6*l+9+r))
  else if i < 6*l+13+r+t then 2*l+2+3*(i-(6*l+9+r+t))
  else if i < 6*l+13+2*r+t then 4*l+14+2*(i-(6*l+13+r+t))
  else if i < 6*l+13+2*r+2*t then 6*l+14+2*r+2*(i-(6*l+13+2*r+t))
  else i

private theorem shape (r t l i : ℕ) :
    (0 ≤ i ∧ i < 2*l ∧ place r t l i = i) ∨
    (2*l ≤ i ∧ i < 4*l ∧ place r t l i = i+13) ∨
    (4*l ≤ i ∧ i < 6*l ∧ place r t l i = i+13+2*r) ∨
    (6*l ≤ i ∧ i < 6*l+1 ∧ place r t l i = 2*l) ∨
    (6*l+1 ≤ i ∧ i < 6*l+9 ∧ place r t l i = 2*l+1+3*((i-(6*l+1))/2)+2*((i-(6*l+1))%2)) ∨
    (6*l+9 ≤ i ∧ i < 6*l+9+r ∧ place r t l i = 4*l+13+2*(i-(6*l+9))) ∨
    (6*l+9+r ≤ i ∧ i < 6*l+9+r+t ∧ place r t l i = 6*l+13+2*r+2*(i-(6*l+9+r))) ∨
    (6*l+9+r+t ≤ i ∧ i < 6*l+13+r+t ∧ place r t l i = 2*l+2+3*(i-(6*l+9+r+t))) ∨
    (6*l+13+r+t ≤ i ∧ i < 6*l+13+2*r+t ∧ place r t l i = 4*l+14+2*(i-(6*l+13+r+t))) ∨
    (6*l+13+2*r+t ≤ i ∧ i < 6*l+13+2*r+2*t ∧ place r t l i = 6*l+14+2*r+2*(i-(6*l+13+2*r+t))) ∨
    (6*l+13+2*r+2*t ≤ i ∧ True ∧ place r t l i = i) := by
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
  by_cases h5 : i < 6*l+9+r
  · rw [ite_eq_left h5]; exact Or.inl ⟨by omega,h5,rfl⟩
  rw [ite_eq_right h5]
  apply Or.inr
  by_cases h6 : i < 6*l+9+r+t
  · rw [ite_eq_left h6]; exact Or.inl ⟨by omega,h6,rfl⟩
  rw [ite_eq_right h6]
  apply Or.inr
  by_cases h7 : i < 6*l+13+r+t
  · rw [ite_eq_left h7]; exact Or.inl ⟨by omega,h7,rfl⟩
  rw [ite_eq_right h7]
  apply Or.inr
  by_cases h8 : i < 6*l+13+2*r+t
  · rw [ite_eq_left h8]; exact Or.inl ⟨by omega,h8,rfl⟩
  rw [ite_eq_right h8]
  apply Or.inr
  by_cases h9 : i < 6*l+13+2*r+2*t
  · rw [ite_eq_left h9]; exact Or.inl ⟨by omega,h9,rfl⟩
  rw [ite_eq_right h9]
  apply Or.inr
  exact ⟨by omega,trivial,rfl⟩

set_option maxHeartbeats 750000 in
theorem distinct (r t l : ℕ) : Function.Injective (place r t l) := by
  intro i j e
  rcases shape r t l i with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;>
    rcases shape r t l j with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega

def address (r t c l : ℕ) (i : Fin (width r t c l)) : Fin (width r t c l) :=
  let p := c*256+3*l
  if i.val < p then i else
    ⟨p + place r t l (i.val-p),by
      have := i.isLt
      unfold width at this ⊢
      dsimp only [p,place]
      repeat' split
      all_goals omega⟩

def perm (r t c l : ℕ) : Equiv.Perm (Fin (width r t c l)) :=
  Equiv.ofBijective (address r t c l) (Finite.injective_iff_bijective.mp (by
    intro i j e
    have h := congrArg Fin.val e
    apply Fin.ext
    simp only [address] at h
    split_ifs at h <;> (try dsimp only at h) <;> try omega
    exact (by have := distinct r t l (Nat.add_left_cancel h); omega)))

def linear (r t c l : ℕ) : Words (width r t c l) ≃ Words (width r t c l) :=
  Equiv.arrowCongr (perm r t c l).symm (Equiv.refl _)


def size (r t l : ℕ) := 9*l+9+r+t

def split (r t : ℕ) (d : Description) (l : ℕ) :
    Words (width r t (cells d) l) ≃ Blocks d (Words (r+t)) × Words (size r t l) :=
  let c := cells d
  let eq : width r t c l = c*256 + size r t l + (r+t+4) := by unfold width size; omega
  let cast : Words (width r t c l) ≃ Words (c*256 + size r t l + (r+t+4)) :=
    Equiv.arrowCongr (finCongr eq) (Equiv.refl _)
  let reorder : ((Private c × Words (size r t l)) × Stream (Words (r+t))) ≃
      Blocks d (Words (r+t)) × Words (size r t l) :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun y => ((y.1.1,y.2),y.1.2),fun _ => rfl,fun _ => rfl⟩
  (linear r t c l).trans (cast.trans ((Slots.cut _ _).trans ((Equiv.prodCongr
    ((Slots.cut _ _).trans (Equiv.prodCongr (Layouts.group c) (Equiv.refl _))) (Slots.stream (r+t))).trans reorder)))


#print axioms split
#print axioms distinct
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
