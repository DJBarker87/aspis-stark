import StarkGen.Bytecode.SeededSplit

/-! mask.rs::below_limit on a little-endian digest, and the precise
prefix of the counter requests that prefix.rs::draw issues. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open V2.ZK
open V2.Sound (F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

def fourLimbs (x : ℕ) (a b c d : ℕ) : Bool :=
  let u := x / 2^64
  let v := u / 2^64
  let w := v / 2^64
  if w != d then decide (w < d)
  else if v % 2^64 != c then decide (v % 2^64 < c)
  else if u % 2^64 != b then decide (u % 2^64 < b)
  else decide (x % 2^64 < a)

def below (x : Digest) :=
  fourLimbs x.val 0x00004fffffffdd00 0x00001bffffffba00 0xfffffffffffffba0 0xffffffffffffffff

theorem below_iff (x : Digest) : below x = true ↔ x.val < radix - radix % orderF := by
  rw [← limit]
  simp only [below,fourLimbs,bne_iff_ne,decide_eq_true_eq]
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

def scan : List Bytes → Oracle → List Bytes × Option F
  | [], _ => ([],none)
  | k::ks, f =>
    if below (f k) then ([k],some (reduce decodeF (f k)))
    else let y := scan ks f
         (k :: y.1,y.2)

theorem scan_exact (n : ℕ) (ks : Fin n → Bytes) (f : Oracle) :
    (scan (List.ofFn ks) f).2 = counter decodeF n (fun i => f (ks i)) := by
  induction n with
  | zero => simp [scan,counter]
  | succ n ih =>
    rw [List.ofFn_succ,scan,counter]
    simp only [below_iff,V2.ZK.draw,reduce]
    split
    · rfl
    · exact ih (fun i => ks i.succ)

theorem scan_log (ks : List Bytes) (f : Oracle) :
    ∃ tail, ks = (scan ks f).1 ++ tail ∧ ((scan ks f).2 = none → tail = []) := by
  induction ks with
  | nil => exact ⟨[],rfl,fun _ => rfl⟩
  | cons k ks ih =>
    rw [scan]
    split
    · exact ⟨ks,rfl,by simp⟩
    · obtain ⟨tail,h,g⟩ := ih
      exact ⟨tail,congrArg (List.cons k) h,g⟩

open Bytecode
theorem prefix_draw {d : Description} {b l : ℕ} (nc : cells d = number b)
    (hb : b ≤ 253) (hl : l ≤ 2^32) (v : Words (4+slots b l)) (f : Oracle)
    (i : Fin (cells d)) :
    (scan (List.ofFn fun t : Fin 256 =>
      encode (.cell (v (seedPin 0)) (location hb (Fin.cast nc i)) t)) f).2 =
      counter decodeF 256 ((Slots.rearrange nc l (supply (padded hb hl) v f)).1.1 i) := by
  rw [scan_exact,Slots.selected]
  rfl

#print axioms below_iff
#print axioms scan_exact
#print axioms scan_log
#print axioms prefix_draw
end StarkGen.Zk.Prefix.Seeded
