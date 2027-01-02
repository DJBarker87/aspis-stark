import StarkGen.Bytecode.SeededAgreement

/-! Positions of the public blocks on a strict prefix and recovery of both private arrays after successful collection. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Tapes
def Same (x y : X d) (k : ℕ) :=
  pre decodeF x = pre decodeF y ∧
    ∀ j < k, extendAt x.2.2.2.2 j = extendAt y.2.2.2.2 j

variable {x y : X d} {k : ℕ}

theorem Same.weaken (a : Same x y k) {j : ℕ} (h : j ≤ k) : Same x y j :=
  ⟨a.1,fun i hi => a.2 i (lt_of_lt_of_le hi h)⟩

theorem addr (r t c l : ℕ) (i : Fin (width r t c l)) (h : c*256+3*l ≤ i.val) :
    (address r t c l i).val = c*256+3*l+place r t l (i.val - (c*256+3*l)) := by
  unfold address
  dsimp only
  erw [ite_eq_right (not_lt.mpr h)]

def pos (d : Description) (j : ℕ) (h : j < mid d + last d + 4) : Fin (m d) :=
  ⟨cells d*256+n d+j,by unfold m width n size; omega⟩

def time (d : Description) (j : ℕ) :=
  if j < 4 then 2*leaves d+2+3*j
  else if j < mid d+4 then 4*leaves d+14+2*(j-4)
  else 6*leaves d+14+2*mid d+2*(j-(mid d+4))

private theorem streamPlace (l r t c j : ℕ) (h : j < r+t+4) :
    place r t l (c*256+(9*l+9+r+t)+j-(c*256+3*l)) =
    if j < 4 then 2*l+2+3*j else if j < r+4 then 4*l+14+2*(j-4)
    else 6*l+14+2*r+2*(j-(r+4)) := by
  rw [show c*256+(9*l+9+r+t)+j-(c*256+3*l) = 6*l+9+r+t+j by omega]
  dsimp only [place]
  repeat' split
  all_goals omega

theorem whenAt (j : ℕ) (h : j < mid d + last d + 4) :
    (address (mid d) (last d) (cells d) (leaves d) (pos d j h)).val =
      startAt d + time d j := by
  erw [addr (mid d) (last d) (cells d) (leaves d) (pos d j h) (by dsimp [pos,n,size]; omega)]
  apply congrArg (Nat.add (startAt d))
  exact streamPlace (leaves d) (mid d) (last d) (cells d) j h

variable (b : Blocks d (R d)) (i : Fin (m d))

theorem priv (h : startAt d ≤ i.val) : (prefixAt b i).1 = b.1 := by
  let v := (layout d).symm (b,0)
  have e : (layout d v).1 = b := by simp [v]
  funext j t
  change (layout d (before (d := d) i v)).1.1 j t = _
  have lt : (cell (d := d) j t).val < startAt d :=
    lt_of_lt_of_le (finProdFinEquiv (j,t)).isLt (Nat.le_add_right _ _)
  rw [atCell,before,ite_eq_left (show cell (d := d) j t < i from Fin.mk_lt_mk.mpr (lt_of_lt_of_le lt h)),
    ← atCell (d := d) v,e]

theorem same (gate : 2*leaves d+13 ≤ i.val-startAt d)
    (early : ∀ j < k, j < mid d+last d → time d (j+4) < i.val-startAt d) :
    Same (prefixAt b i).2 b.2 k := by
  let v := (layout d).symm (b,0)
  have e : (layout d v).1 = b := by simp [v]
  let a := before (d := d) i v
  have keep (j : ℕ) (hj : j < mid d+last d+4) (lt : time d j < i.val-startAt d) :
      a (address (mid d) (last d) (cells d) (leaves d) (pos d j hj)) =
        v (address (mid d) (last d) (cells d) (leaves d) (pos d j hj)) := by
    apply ite_eq_left
    change (address (mid d) (last d) (cells d) (leaves d) (pos d j hj)).val < i.val
    rw [whenAt]
    omega
  change Same (layout d a).1.2 b.2 k
  rw [← e]
  constructor
  · have one (j : ℕ) (hj : j < 4) := keep j (by omega) (by rw [time,ite_eq_left hj]; omega)
    have p : (layout d a).1.2.1 = (layout d v).1.2.1 := one 0 (by decide)
    have q : (layout d a).1.2.2.1 = (layout d v).1.2.2.1 := one 1 (by decide)
    have r : (layout d a).1.2.2.2.1 = (layout d v).1.2.2.2.1 := one 2 (by decide)
    have s : (layout d a).1.2.2.2.2.1 = (layout d v).1.2.2.2.2.1 := one 3 (by decide)
    rw [pre,pre,p,q,r,s]
  · intro j hj
    unfold extendAt
    split
    next lt => exact keep (j+4) (by omega) (early j hj lt)
    · rfl

theorem mid_prefix (h : 4*leaves d+13 ≤ i.val-startAt d)
    (le : k ≤ mid d) (atK : 4*leaves d+13+2*k ≤ i.val-startAt d) :
    Same (prefixAt b i).2 b.2 k := by
  apply same b i (by omega)
  intro j hj _
  unfold time
  repeat' split
  all_goals omega

theorem tail_prefix (h : 6*leaves d+13+2*mid d+2*k ≤ i.val-startAt d) :
    Same (prefixAt b i).2 b.2 (mid d+k) := by
  apply same b i (by omega)
  intro j hj _
  unfold time
  repeat' split
  all_goals omega

theorem FromCollect {A B : Type} (f : A → B) (g : A) (xs : List (Option A)) (ys : List B)
    (e : collect (xs.map (Option.map f)) = some ys) :
    (∀ x ∈ xs, Option.isSome x = true) ∧ xs.map (fun x => f (x.getD g)) = ys := by
  induction xs generalizing ys with
  | nil => simp [collect] at e; simp [← e]
  | cons a xs ih =>
    cases a with
    | none => contradiction
    | some z =>
      simp only [List.map_cons,Option.map_some,collect] at e
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨ha,hb⟩ := ih _ ht
      simp [hb]; exact ha

theorem collected {A : Type} (xs : List (Option A)) (yes : ∀ x ∈ xs, x.isSome = true) :
    (collect xs).isSome = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at yes
    cases x with
    | none => simp at yes
    | some a => simp [collect,ih yes.2]

theorem success {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Msg d) (ok : output c w b = some v) :
    early (d := d) b.1 = true ∧ complete (d := d) b.1 = true ∧
      v = produce c w b.2 (loadInput (d := d) b.1) := by
  let xs := values (d := d) b.1
  unfold output at ok
  dsimp only at ok
  split at ok
  next u z hu hz =>
    split at ok
    · obtain ⟨ha,ea⟩ := FromCollect (fun y => coordinates y 0) 0 (xs.take (NB d)) u hu
      have hz' : collect ((xs.drop (NB d)).map (Option.map id)) = some z := by simpa using hz
      obtain ⟨hb,eb⟩ := FromCollect id 0 (xs.drop (NB d)) z hz'
      have yes : ∀ x ∈ xs, x.isSome = true := by
        intro x hx
        rw [← List.take_append_drop (NB d) xs] at hx
        exact (List.mem_append.mp hx).elim (ha x) (hb x)
      refine ⟨collected _ (fun x h => yes x (List.mem_of_mem_take h)),collected _ yes,?_⟩
      rw [← Option.some.inj ok]
      simp only [loadInput]
      dsimp only [xs,id] at ea eb
      rw [ea,eb]
    · contradiction
  · contradiction

#print axioms same
#print axioms success
end Tapes

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
