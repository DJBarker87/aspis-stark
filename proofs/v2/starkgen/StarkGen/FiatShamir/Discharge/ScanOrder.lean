import StarkGen.FiatShamir.Discharge.Ordered
import StarkGen.FiatShamir.Schedule

/-! Query coordinates of the grouped oracle and the byte verifier.
Both indexing functions take a block and a word within that block.
The distinction matters before discarding duplicate indices. -/

open V2.Sound.RO
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge

/-- The pre-correction coordinates, for the regression example. -/
def groupedOffset (n : ℕ) : Fin n × Fin 8 ≃ Fin (8*n) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem grouped_index {n : ℕ} (b : Fin n) (i : Fin 8) :
    (groupedOffset n (b,i)).val = b.val + n*i.val := rfl

/-- Only the one-block configuration makes the two coordinate maps equal. -/
theorem offsets_eq_iff {n : ℕ} (hn : 0 < n) :
    groupedOffset n = byteOffset n ↔ n = 1 := by
  constructor
  · intro h
    have hi := congrArg (fun f : Fin n × Fin 8 ≃ Fin (8*n) => (f (⟨0,hn⟩,1)).val) h
    change 0 + n*1 = 1 + 8*0 at hi
    omega
  · rintro rfl
    ext ⟨b,i⟩
    rw [grouped_index, byte_index]
    omega

def blockWord (v : Digest) (i : Fin 8) : Fin (2^32) :=
  let h : (2^32)^8 = radix := by unfold radix; norm_num
  (finFunctionFinEquiv (m := 2^32) (n := 8)).symm ((finCongr h).symm v) i

open V2.Sound.RO.Exchange.Payload (word) in
/-- Bridge from a digit of the packed digest to the actual scanBlock read. -/
theorem octets_word (a : Digest) (i : Fin 8) :
    word (octets a) (4*i.val) = (blockWord a i).val := by
  have part (k : ℕ) (hk : k < 32) :
      ((octets a)[k]?.getD 0).toNat = a.val / 256^k % 256 := by
    rw [List.getElem?_eq_getElem (by rw [octets_length]; exact hk)]
    simp only [octets, List.getElem_ofFn, Option.getD_some]
    exact UInt8.toNat_ofNat_of_lt' (Fin.isLt _)
  unfold word
  rw [part _ (by omega), part _ (by omega), part _ (by omega), part _ (by omega)]
  change _ = a.val / (2^32)^i.val % (2^32)
  rw [pow_add, pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, pow_mul, show (256:ℕ)^4 = 2^32 from rfl]
  omega

variable (d : Description) (reg : Registered d)

local notation "B" => d.protocol.queryBlocks
local notation "I" => StarkGen.IOP.Line₁ (Last (depthOf d reg))

/-- Exact indexing of the equivalence used by genBundle. -/
theorem packed_word (x : Fin (8*B) → I) (extra : Fin (8*B) → Fin (2^(32-treeLevels d)))
    (b : Fin B) (i : Fin 8) :
    blockWord (genScanWords d reg (x,extra) b) i =
      genWordEquiv d reg (x (byteOffset B (b,i)), extra (byteOffset B (b,i))) := by
  unfold blockWord genScanWords
  simp only [Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map, Equiv.symm_apply_apply]
  rfl

theorem packed_low (v : I × Fin (2^(32-treeLevels d))) :
    (genWordEquiv d reg v).val % 2^treeLevels d = (lineCardEquiv d reg v.1).val := by
  change ((lineCardEquiv d reg v.1).val + 2^treeLevels d * v.2.val) % 2^treeLevels d = _
  simp [Nat.mod_eq_of_lt (lineCardEquiv d reg v.1).isLt]

/-- This is an index permutation before a scan. It preserves the uniform
law of the raw vector. A sample-set permutation after a scan is different. -/
def inByteOrder (n : ℕ) : Equiv.Perm (Fin (8*n)) :=
  (byteOffset n).symm.trans (groupedOffset n)

theorem byte_word (x : Fin (8*B) → I) (extra : Fin (8*B) → Fin (2^(32-treeLevels d)))
    (b : Fin B) (i : Fin 8) :
    (blockWord (genScanWords d reg (x,extra) b) i).val % 2^treeLevels d =
      (lineCardEquiv d reg (x (byteOffset B (b,i)))).val := by
  rw [packed_word, packed_low]

open V2.Sound.RO.Exchange.Payload (word) in
theorem scan_read (x : Fin (8*B) → I) (extra : Fin (8*B) → Fin (2^(32-treeLevels d)))
    (b : Fin B) (i : Fin 8) :
    word (octets (genScanWords d reg (x,extra) b)) (4*i.val) % 2^treeLevels d =
      (lineCardEquiv d reg (x (byteOffset B (b,i)))).val := by
  rw [octets_word, packed_word, packed_low]

/-- Swapping the first two draws has no effect on the set scan for q ≥ 2. -/
theorem collect_swap {J : Type} {q n : ℕ} (h : 2 ≤ q) (a b : J) (tail : Fin n → J) :
    collectN q (n+2) (Fin.cons a (Fin.cons b tail)) ∅ =
      collectN q (n+2) (Fin.cons b (Fin.cons a tail)) ∅ := by
  have h₀ : 0 ≠ q := by omega
  have h₁ : 1 ≠ q := by omega
  simp only [collectN, Finset.card_empty, h₀, h₁, ite_false, Fin.cons_zero, Fin.tail_cons,
    show insert a (∅ : Finset J) = {a} from rfl, show insert b (∅ : Finset J) = {b} from rfl,
    Finset.card_singleton]
  rw [Finset.pair_comm]

/-- Word one of block zero has different flat indices on a registered
ordinary instance. The first 21 distinct draws may stop mid-block. -/
theorem fib_offsets :
    let f := Fibonacci.vector 10 13 21
    Registered f ∧ Scope f ∧ f.masked = false ∧
      (groupedOffset f.protocol.queryBlocks (⟨0,by decide⟩,1)).val = 8 ∧
      (byteOffset f.protocol.queryBlocks (⟨0,by decide⟩,1)).val = 1 :=
  ⟨Fibonacci.registered_10_13.1, Fibonacci.registered_10_13.2, rfl, rfl, rfl⟩

/-- On a fresh injective suffix only the first q - s.card positions count. -/
theorem collect_fresh {J : Type} {n q : ℕ} (x : Fin n → J) (s : Finset J)
    (inj : Function.Injective x) (fresh : ∀ i, x i ∉ s)
    (lo : s.card ≤ q) (hi : q ≤ s.card + n) :
    (collectN q n x s).card = q ∧ ∀ v, v ∈ collectN q n x s ↔
      v ∈ s ∨ ∃ i, s.card + i.val < q ∧ x i = v := by
  induction n generalizing s with
  | zero => simp [collectN, show s.card = q by omega]
  | succ n ih =>
    rw [collectN]
    split
    · rename_i h
      exact ⟨h, fun v => ⟨Or.inl, fun e => e.elim id (by rintro ⟨i,hl,_⟩; omega)⟩⟩
    · have card := Finset.card_insert_of_notMem (fresh 0)
      have ht : Function.Injective (Fin.tail x) := fun i j h =>
        Fin.succ_injective _ (inj h)
      have dis (i : Fin n) : Fin.tail x i ∉ insert (x 0) s := by
        rw [Finset.mem_insert]
        exact not_or.mpr ⟨inj.ne (Fin.succ_ne_zero i), fresh i.succ⟩
      obtain ⟨hc,hm⟩ := ih _ _ ht dis (by omega) (by omega)
      refine ⟨hc, fun v => ?_⟩
      rw [hm, Finset.mem_insert, card]
      constructor
      · rintro ((rfl | hv) | ⟨i,hi,rfl⟩)
        · exact Or.inr ⟨0,by simp; omega,rfl⟩
        · exact Or.inl hv
        · exact Or.inr ⟨i.succ,by rw [Fin.val_succ]; omega,rfl⟩
      · rintro (hv | ⟨i,hi,rfl⟩)
        · exact Or.inl (Or.inr hv)
        · cases i using Fin.cases with
          | zero => exact Or.inl (Or.inl rfl)
          | succ j => exact Or.inr ⟨j,by rw [Fin.val_succ] at hi; omega,rfl⟩

attribute [local irreducible] collectN

/-- No function of the grouped sample set can give the byte-order sample
on every injective vector of the Fibonacci dimensions. -/
theorem scan_not_factored {J : Type} (x : Fin 64 → J) (inj : Function.Injective x) :
    ¬ ∃ f : Finset J → Finset J, ∀ y : Fin 64 → J, Function.Injective y →
      f (collectN 21 64 y ∅) = collectN 21 64 (y ∘ inByteOrder 8) ∅ := by
  rintro ⟨f,h⟩
  let p := Equiv.swap (0 : Fin 64) 3
  let t := inByteOrder 8
  have mem (e : Equiv.Perm (Fin 64)) (v : J) :
      v ∈ collectN 21 64 (x ∘ e) ∅ ↔ ∃ i, i.val < 21 ∧ x (e i) = v := by
    simpa only [Finset.notMem_empty, false_or, Finset.card_empty, zero_add, Function.comp_apply]
      using (collect_fresh (q := 21) (x ∘ e) ∅ (inj.comp e.injective)
        (by simp) (by simp) (by simp)).2 v
  have small (i : Fin 64) (hi : i.val < 21) : (p i).val < 21 := by
    by_cases hz : i = 0
    · subst i; simp [p]
    by_cases ht : i = 3
    · subst i; simp [p]
    rw [show p i = i from Equiv.swap_apply_of_ne_of_ne hz ht]
    exact hi
  have same : collectN 21 64 x ∅ = collectN 21 64 (x ∘ p) ∅ := by
    ext v
    change v ∈ collectN 21 64 (x ∘ Equiv.refl _) ∅ ↔ _
    rw [mem, mem]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨p i,small i hi,by simp [p]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨p i,small i hi,rfl⟩
  have eq := (h _ inj).symm.trans ((congrArg f same).trans (h _ (inj.comp p.injective)))
  have hz : x 0 ∈ collectN 21 64 (x ∘ t) ∅ := (mem t _).mpr ⟨0,by decide,rfl⟩
  rw [eq] at hz
  obtain ⟨i,hi,he⟩ := (mem (t.trans p) _).mp hz
  have e : p (t i) = p 3 := (inj he).trans (Equiv.swap_apply_right _ _).symm
  have hi' : i = 24 := t.injective (p.injective e : t i = t 24)
  subst i
  exact (by decide : ¬ (24 : Fin 64).val < 21) hi

theorem fib_scan :
    let f := Fibonacci.vector 10 13 21
    let J := StarkGen.IOP.Line₁ (Last (depthOf f Fibonacci.registered_10_13.1))
    ¬ ∃ g : Finset J → Finset J, ∀ y : Fin (8*f.protocol.queryBlocks) → J,
      Function.Injective y →
      g (collectN f.protocol.queries f.protocol.queryDraws y ∅) =
        collectN f.protocol.queries f.protocol.queryDraws (y ∘ inByteOrder f.protocol.queryBlocks) ∅ := by
  let e := (lineCardEquiv _ Fibonacci.registered_10_13.1).symm
  exact scan_not_factored (e ∘ Fin.castLE (show 64 ≤ 2^21 by decide))
    (e.injective.comp (fun i j h => Fin.ext (congrArg (@Fin.val (2^21)) h)))

#print axioms octets_word
#print axioms scan_read
#print axioms fib_scan
#print axioms collect_fresh
#print axioms scan_not_factored

#print axioms offsets_eq_iff
#print axioms packed_word
#print axioms packed_low
#print axioms byte_word
#print axioms collect_swap
#print axioms fib_offsets

end StarkGen.FiatShamir.Discharge
