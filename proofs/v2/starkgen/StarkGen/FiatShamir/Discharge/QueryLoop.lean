import StarkGen.FiatShamir.Discharge.ScanOrder

/-! Relate the list of first occurrences to both loops in the byte verifier.
The suffix after the last block read by the verifier is unrestricted. -/

open V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem scanBlock_eq (nq draws levels : ℕ) (b : Digest) (fuel i : ℕ)
    (acc : List ℕ) (used : ℕ) (xs : List ℕ) (hu : used ≤ draws)
    (words : ∀ j < fuel, xs[j]? = some (word (octets b) (4*(i+j)) % 2^levels)) :
    let out := scanBlock nq draws levels b fuel i acc used
    (out.2.2 = false → out.2.1 = used + fuel ∧ out.2.1 ≤ draws) ∧
    firstN nq (xs.take (draws-used)) acc =
      if out.2.2 then out.1 else firstN nq ((xs.drop fuel).take (draws-out.2.1)) out.1 := by
  induction fuel generalizing i acc used xs with
  | zero => simp [scanBlock, hu]
  | succ fuel ih =>
    cases xs with
    | nil => simpa using words 0 (by omega)
    | cons x xs =>
      have hx : x = word (octets b) (4*i) % 2^levels := by simpa using words 0 (by omega)
      subst x
      rw [scanBlock]
      split
      · rename_i h
        rcases h with h|h
        · simp only [Bool.true_eq_false, false_implies, ↓reduceIte, true_and]
          cases (draws-used) <;> simp [firstN,h]
        · simp [h, firstN]
      · rename_i h
        have next := ih (i+1) (retain acc (word (octets b) (4*i) % 2^levels)) (used+1) xs
          (by omega) (fun j hj => by
            simpa only [List.getElem?_cons_succ, show i + (j+1) = i+1+j by omega]
              using words (j+1) (by omega))
        rw [show draws-used = (draws-(used+1))+1 by omega, List.take_succ_cons, firstN,
          ite_eq_right (not_or.mp h).1, List.drop_succ_cons]
        rw [show used+1+fuel = used+(fuel+1) by omega] at next
        by_cases hmem : word (octets b) (4*i) % 2^levels ∈ acc <;>
          simpa only [retain, hmem, ↓reduceIte] using next

variable (d : Description) (reg : Registered d)

local notation "B" => d.protocol.queryBlocks
local notation "I" => StarkGen.IOP.Line₁ (Last (depthOf d reg))

/-- Agreement on the actual block reads, including the advance at a
block boundary. Stopping within a block imposes no further equalities. -/
def Served (hash : Hash) (blocks : Fin B → Digest) :
    ℕ → ℕ → Digest → List ℕ → ℕ → Prop
  | 0, _, _, _, _ => True
  | n+1, k, state, acc, used =>
    ∀ b next, hash (octets state ++ [1]) = some b → hash (octets state ++ [2]) = some next →
      (∀ h : k < B, b = blocks ⟨k,h⟩) ∧
      let out := scanBlock d.protocol.queries d.protocol.queryDraws (treeLevels d) b 8 0 acc used
      (out.2.2 = false → Served hash blocks n (k+1) next out.1 out.2.1)

/-- Complete the partial oracle off the executed prefix. Only the replies
read by the loop are used in the comparison. -/
def stateAt (hash : Hash) (a : Digest) : ℕ → Digest
  | 0 => a
  | k+1 => (hash (octets (stateAt hash a k) ++ [2])).getD 0

def blockTape (hash : Hash) (a : Digest) (b : Fin B) :=
  (hash (octets (stateAt hash a b.val) ++ [1])).getD 0

theorem served_tape (hash : Hash) (a : Digest) (n k : ℕ) (acc : List ℕ) (used : ℕ) :
    Served d hash (blockTape d hash a) n k (stateAt hash a k) acc used := by
  induction n generalizing k acc used with
  | zero => exact True.intro
  | succ n ih =>
    intro b next hb hn
    constructor
    · intro h
      simp [blockTape,hb]
    · dsimp only
      intro _
      have step : next = stateAt hash a (k+1) := by rw [stateAt,hn]; rfl
      rw [step]
      exact ih _ _ _

def labels (x : Fin (8*B) → I) :=
  (List.ofFn x).map (fun u => (lineCardEquiv d reg u).val)

attribute [local irreducible] scanBlock firstN

theorem loop_eq (hash : Hash) (x : Fin (8*B) → I) (extra : Fin (8*B) → Fin (2^(32-treeLevels d)))
    (n k : ℕ) (state : Digest) (acc : List ℕ) (used : ℕ) (ys : List ℕ) (last : Digest)
    (size : k+n = B) (pos : used = 8*k) (hu : used ≤ d.protocol.queryDraws)
    (supply : Served d hash (genScanWords d reg (x,extra)) n k state acc used)
    (run : queryLoop d hash n state acc used = some (ys,last)) :
    firstN d.protocol.queries (((labels d reg x).drop used).take (d.protocol.queryDraws-used)) acc =
      ys := by
  induction n generalizing k state acc used with
  | zero =>
    rw [queryLoop] at run
    cases run
    have len : (labels d reg x).length ≤ used := by simp [labels]; omega
    rw [List.drop_eq_nil_of_le len, List.take_nil, firstN]
  | succ n ih =>
    have hk : k < B := by omega
    rw [queryLoop] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨b,hb,next,hn,run⟩ := run
    obtain ⟨matchB,tail⟩ := supply b next hb hn
    have words (j : ℕ) (hj : j < 8) :
        ((labels d reg x).drop used)[j]? =
          some (word (octets b) (4*(0+j)) % 2^treeLevels d) := by
      rw [matchB hk, zero_add, scan_read d reg x extra ⟨k,hk⟩ ⟨j,hj⟩]
      rw [List.getElem?_drop, labels, List.getElem?_map, List.getElem?_ofFn,
        dite_eq_left (show used+j < 8*B by omega), Option.map_some]
      congr 4
      apply Fin.ext
      rw [byte_index]
      dsimp
      omega
    have spec := scanBlock_eq d.protocol.queries d.protocol.queryDraws (treeLevels d)
      b 8 0 acc used _ hu words
    rw [spec.2]
    let out := scanBlock d.protocol.queries d.protocol.queryDraws (treeLevels d) b 8 0 acc used
    change (if out.2.2 then some (out.1,next) else
      queryLoop d hash n next out.1 out.2.1) = some (ys,last) at run
    cases he : out.2.2 with
    | true =>
      rw [ite_eq_left he] at run
      rw [ite_eq_left rfl]
      exact (Prod.mk.inj (Option.some.inj run)).1
    | false =>
      rw [ite_eq_right (by rw [he]; decide)] at run
      rw [ite_eq_right (by decide : ¬false = true), List.drop_drop, ← (spec.1 he).1]
      exact ih (k+1) next out.1 out.2.1 (by omega) (by rw [(spec.1 he).1]; omega)
        (spec.1 he).2 (tail he) run

/-- Success gives the ordered coin, including all duplicate skips. -/
theorem queries_order (hash : Hash) (x : Fin (8*B) → I) (extra : Fin (8*B) → Fin (2^(32-treeLevels d)))
    (s a last : Digest) (payload : Bytes) (ys : List ℕ)
    (absorb : hash (absorbInput s 34 payload) = some a)
    (supply : Served d hash (genScanWords d reg (x,extra)) B 0 a [] 0)
    (ok : queries hash s d 34 payload = some (ys,last)) :
    ∃ t, chooseOrdered (cfgOf d) d.protocol.queryDraws x = some t ∧
      ys = List.ofFn (fun j => (lineCardEquiv d reg (StarkGen.IOP.order (cfgOf d) t j).val).val) := by
  unfold queries at ok
  cases h : queryLoop d hash B a [] 0 with
  | none => simp [absorb,h] at ok
  | some v =>
    obtain ⟨us,z⟩ := v
    have hl : us.length = d.protocol.queries := by
      by_contra ne
      simp [absorb,h,guard,ne] at ok
    simp [absorb,h,guard,hl] at ok
    obtain ⟨rfl,rfl⟩ := ok
    let f := fun u : I => (lineCardEquiv d reg u).val
    have inj : Function.Injective f := Fin.val_injective.comp (lineCardEquiv d reg).injective
    have he := loop_eq d reg hash x extra B 0 a [] 0 us z (zero_add _) rfl (Nat.zero_le _) supply h
    rw [List.drop_zero, Nat.sub_zero, labels, ← List.map_take] at he
    have eq := firstN_map f inj (cfgOf d).q ((List.ofFn x).take d.protocol.queryDraws) []
    have got := eq.symm.trans he
    obtain ⟨t,ht⟩ := (scan_complete (cfgOf d) (draws := d.protocol.queryDraws) x).mpr
      (by rw [← List.length_map (f := f), got]; exact hl)
    refine ⟨t,ht,?_⟩
    rw [← got, (scan_eventN _ _ _).mp ht,
      listed, List.map_ofFn]
    rfl

/-- For the completed oracle tape every successful loop has precisely
the Rust acceptance condition. No density is conditioned on completion. -/
theorem loop_complete (hash : Hash) (a last : Digest) (ys : List ℕ)
    (run : queryLoop d hash B a [] 0 = some (ys,last)) :
    let x := ((genScanWords d reg).symm (blockTape d hash a)).1
    (∃ t, chooseOrdered (cfgOf d) d.protocol.queryDraws x = some t) ↔
      ys.length = d.protocol.queries := by
  let u := (genScanWords d reg).symm (blockTape d hash a)
  have hs : Served d hash (genScanWords d reg (u.1,u.2)) B 0 a [] 0 := by
    rw [Prod.mk.eta, show genScanWords d reg u = blockTape d hash a from Equiv.apply_symm_apply _ _]
    exact served_tape d hash a B 0 [] 0
  have he := loop_eq d reg hash u.1 u.2 B 0 a [] 0 ys last (zero_add _) rfl (Nat.zero_le _) hs run
  let f := fun v : I => (lineCardEquiv d reg v).val
  have inj : Function.Injective f := Fin.val_injective.comp (lineCardEquiv d reg).injective
  rw [List.drop_zero, Nat.sub_zero, labels, ← List.map_take] at he
  have eq := firstN_map f inj (cfgOf d).q ((List.ofFn u.1).take d.protocol.queryDraws) []
  have len := congrArg List.length (eq.symm.trans he)
  rw [List.length_map] at len
  exact (scan_complete (cfgOf d) (draws := d.protocol.queryDraws) u.1).trans
    (by rw [len]; rfl)

#print axioms served_tape
#print axioms loop_complete
#print axioms scanBlock_eq
#print axioms loop_eq
#print axioms queries_order
end StarkGen.FiatShamir.Discharge.Rust
