import StarkGen.FiatShamir.Discharge.History
import StarkGen.FiatShamir.Discharge.Trees

/-! Authentication through the merged tree. The sibling shortcut
consumes two nodes exactly when they are the even and odd children of
the same parent. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def ascending (xs : List Node) := xs.Pairwise (fun p q => p.1 < q.1)
def descending (xs : List Node) := xs.Pairwise (fun p q => q.1 < p.1)

theorem push_sorted {i j : ℕ} {a b : Digest} {xs : List Node}
    (h : descending ((i,a)::xs)) (lt : i < j) :
    descending ((j,b)::(i,a)::xs) := by
  refine List.pairwise_cons.mpr ⟨?_,h⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hx
  · exact lt
  · exact lt_trans ((List.pairwise_cons.mp h).1 _ hx) lt

theorem guarded {A : Type} {p : Prop} [Decidable p] {k : Unit → Option A} {y : A}
    (h : (guard p >>= k) = some y) : p ∧ k () = some y := by
  by_cases hp : p
  · exact ⟨hp,by simpa [guard,hp] using h⟩
  · simp [guard,hp] at h

theorem collect_sorted (l : Layout) (x : Bytes) (tree : ℕ) (hash : Hash)
    (ks : List (ℕ × ℕ)) (acc ys : List Node) (sorted : descending acc)
    (ok : collectLeaves l x tree hash ks acc = some ys) :
    ascending ys ∧ (∀ p ∈ acc, p ∈ ys) ∧
    ∀ u i, (u,i) ∈ ks → ∃ v, hash (leafAt l x tree i) = some v ∧ (leafNumber tree u,v) ∈ ys := by
  induction ks generalizing acc with
  | nil =>
    rw [collectLeaves] at ok
    cases Option.some.inj ok
    exact ⟨List.pairwise_reverse.mpr sorted, fun _ h => List.mem_reverse.mpr h,
      by simp⟩
  | cons p ks ih =>
    obtain ⟨u,i⟩ := p
    rw [collectLeaves] at ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨v,hv,ok⟩ := ok
    let key := leafNumber tree u
    have step : ascending ys ∧ (∀ p ∈ acc, p ∈ ys) ∧ (key,v) ∈ ys ∧
        ∀ j k, (j,k) ∈ ks → ∃ w, hash (leafAt l x tree k) = some w ∧ (leafNumber tree j,w) ∈ ys := by
      have push (hs : descending ((key,v)::acc))
          (he : collectLeaves l x tree hash ks ((key,v)::acc) = some ys) :
          ascending ys ∧ (∀ p ∈ acc, p ∈ ys) ∧ (key,v) ∈ ys ∧
            ∀ j k, (j,k) ∈ ks → ∃ w, hash (leafAt l x tree k) = some w ∧
              (leafNumber tree j,w) ∈ ys := by
        obtain ⟨ha,hb,hc⟩ := ih _ hs he
        exact And.intro ha (And.intro (show ∀ p ∈ acc, p ∈ ys from
          fun p hp => hb p (List.mem_cons_of_mem _ hp)) (And.intro (hb _ List.mem_cons_self) hc))
      cases acc with
      | nil => exact push (by simp [descending]) ok
      | cons n ns =>
        obtain ⟨j,w⟩ := n
        dsimp only at ok
        split at ok
        · rename_i eq
          obtain ⟨same,h⟩ := guarded ok
          obtain ⟨ha,hb,hc⟩ := ih _ sorted h
          exact ⟨ha,hb,by rw [← same,show key = j from eq.symm]; exact hb _ List.mem_cons_self,hc⟩
        · obtain ⟨lt,h⟩ := guarded ok
          exact push (push_sorted sorted lt) h
    obtain ⟨ha,hb,head,tail⟩ := step
    refine ⟨ha,hb,?_⟩
    intro j k h
    rcases List.mem_cons.mp h with e|h
    · cases e
      exact ⟨v,hv,head⟩
    · exact tail j k h

def childAt (i : ℕ) (l r : Digest) := if i.testBit 0 then r else l

theorem singleton_child (i : ℕ) (a : Digest) (rest : List Node) (nodes : Bytes)
    {l r : Digest} {tail : List Node} {rem : Bytes}
    (ok : sibling i a rest nodes = some (l,r,tail,rem)) :
    tail = rest ∧ childAt i l r = a := by
  have h := (guarded ok).2
  dsimp only at h
  generalize digest nodes 0 = other at h
  split at h
  · rename_i he
    have e : (a,other,rest,nodes.drop 32) = (l,r,tail,rem) := Option.some.inj h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.2.2.1.symm, by simp [childAt,Nat.testBit,he,e.1]⟩
  · rename_i he
    have e : (other,a,rest,nodes.drop 32) = (l,r,tail,rem) := Option.some.inj h
    simp only [Prod.mk.injEq] at e
    exact ⟨e.2.2.1.symm, by simp [childAt,Nat.testBit,show i%2 = 1 by omega,e.2.1]⟩

theorem children_spec (i : ℕ) (a : Digest) (rest : List Node) (nodes : Bytes)
    {l r : Digest} {tail : List Node} {rem : Bytes}
    (sorted : ascending ((i,a)::rest)) (ok : children i a rest nodes = some (l,r,tail,rem)) :
    ascending tail ∧ (∀ p ∈ tail, i/2 < p.1/2) ∧
    ∀ p ∈ (i,a)::rest, p ∈ tail ∨ (p.1/2 = i/2 ∧ childAt p.1 l r = p.2) := by
  obtain ⟨before,asc⟩ := List.pairwise_cons.mp sorted
  have single (h : sibling i a rest nodes = some (l,r,tail,rem))
      (high : ∀ p ∈ rest, i/2 < p.1/2) :
      ascending tail ∧ (∀ p ∈ tail, i/2 < p.1/2) ∧
        ∀ p ∈ (i,a)::rest, p ∈ tail ∨ (p.1/2 = i/2 ∧ childAt p.1 l r = p.2) := by
    obtain ⟨rfl,hc⟩ := singleton_child i a rest nodes h
    refine ⟨asc,high,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact .inr ⟨rfl,hc⟩
    · exact .inl hp
  cases rest with
  | nil => exact single ok (by simp)
  | cons p ps =>
    obtain ⟨j,b⟩ := p
    have lt : i < j := before _ List.mem_cons_self
    obtain ⟨higher,psasc⟩ := List.pairwise_cons.mp asc
    rw [children] at ok
    split at ok
    · rename_i pair
      cases Option.some.inj ok
      refine ⟨psasc,?_,?_⟩
      · intro p hp
        have h : j < p.1 := higher _ hp
        omega
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl|rfl|h
      · exact .inr ⟨rfl,by simp [childAt,Nat.testBit,show i%2 = 0 by omega]⟩
      · exact .inr ⟨pair.symm,by simp [childAt,Nat.testBit,show j%2 = 1 by omega]⟩
      · exact .inl h
    · rename_i diff
      apply single ok
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · dsimp
        omega
      · have h : j < p.1 := higher _ hp
        omega

#print axioms collect_sorted
#print axioms children_spec
end StarkGen.FiatShamir.Discharge.Rust
