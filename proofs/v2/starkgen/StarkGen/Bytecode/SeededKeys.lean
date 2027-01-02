import StarkGen.Bytecode.SeededCoins

/-! Bytes hashed by prefix.rs::draw, prove.rs::SaltSeeds::from_seed and
commit.rs::salt_at. The oracle accepts arbitrary lists, including queries
outside these three formats. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

abbrev Bytes := List ℕ
abbrev Index := Fin (2^32)
abbrev Cell := Fin 256 × Index

def le : ℕ → ℕ → Bytes
  | 0, _ => []
  | n+1, x => x % 256 :: le n (x / 256)

@[simp] theorem le_length (n x) : (le n x).length = n := by
  induction n generalizing x <;> simp [le, *]

theorem le_inj {n x y : ℕ} (hx : x < 256^n) (hy : y < 256^n)
    (h : le n x = le n y) : x = y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ n ih =>
    simp only [le,List.cons.injEq] at h
    rw [pow_succ] at hx hy
    have := ih (x := x / 256) (y := y / 256) (by omega) (by omega) h.2
    omega

def word (x : Digest) := le 32 x.val
theorem word_inj : Function.Injective word := fun x y h =>
  Fin.ext (le_inj (n := 32) x.isLt y.isLt h)

def idx (x : Index) := le 4 x.val
theorem idx_inj : Function.Injective idx := fun x y h =>
  Fin.ext (le_inj (n := 4) x.isLt y.isLt h)

def treeTag (b : Tree) : ℕ := if b = 0 then 0x71 else if b = 1 then 0xf1 else 0x72
theorem tag_inj : Function.Injective treeTag := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

def prefixTag : Bytes := "ASPIS-STARK:PREFIX:2".toList.map Char.toNat
def saltTag : Bytes := "ASPIS-STARK:PROVER:LEAF-SALTS".toList.map Char.toNat

inductive Packet where
  | branch (w : Digest) (b : Tree)
  | cell (w : Digest) (a : Cell) (counter : Fin 256)
  | salt (w : Digest) (i : Index)
  deriving Inhabited

def encode : Packet → Bytes
  | .branch w b => saltTag ++ (word w ++ [treeTag b])
  | .cell w a i => prefixTag ++ (word w ++ (a.1.val :: (idx a.2 ++ [i.val])))
  | .salt w i => word w ++ idx i

private theorem separate {a b c d : Bytes} (h : a ++ b = c ++ d)
    (hl : a.length = c.length) : a = c ∧ b = d := by
  constructor
  · simpa [hl] using congrArg (List.take c.length) h
  · simpa [hl] using congrArg (List.drop c.length) h

theorem encode_inj : Function.Injective encode := by
  have lp : prefixTag.length = 20 := rfl
  have ls : saltTag.length = 29 := rfl
  intro x y h
  have len := congrArg List.length h
  cases x <;> cases y <;> simp only [encode,List.length_append,List.length_cons,
    List.length_nil,lp,ls,word,idx,le_length] at len <;> try omega
  · simp only [encode,List.append_cancel_left_eq] at h
    obtain ⟨a,b⟩ := separate h (by simp [word])
    exact congrArg₂ Packet.branch (word_inj a) (tag_inj (List.cons.inj b).1)
  · simp only [encode,List.append_cancel_left_eq] at h
    obtain ⟨a,b⟩ := separate h (by simp [word])
    obtain ⟨u,v⟩ := List.cons.inj b
    obtain ⟨i,j⟩ := separate v (by simp [idx])
    rw [word_inj a, Prod.ext (Fin.ext u) (idx_inj i), Fin.ext (List.cons.inj j).1]
  · obtain ⟨a,b⟩ := separate h (by simp [word])
    exact congrArg₂ Packet.salt (word_inj a) (idx_inj b)

def label (k : Bytes) : Digest :=
  match Function.invFun encode k with
  | .branch w _ | .cell w _ _ | .salt w _ => w

theorem label_encode (p : Packet) :
    label (encode p) = match p with
      | .branch w _ | .cell w _ _ | .salt w _ => w := by
  unfold label
  rw [Function.leftInverse_invFun encode_inj]

#print axioms encode_inj
#print axioms label_encode
end StarkGen.Zk.Prefix.Seeded
