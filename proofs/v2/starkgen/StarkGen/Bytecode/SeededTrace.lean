import StarkGen.Bytecode.SeededCache

/-! Byte formats at 9f251841626, for the original masked demos and
allowlist. The AIR id is already public. The calls below exclude
preflight hashing of the description and repeated reads of leaf salts. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete


def leafHash (b : Tree) (payload : Bytes) (salt : Digest) :=
  [0x10,treeTag b] ++ payload ++ word salt

def parentHash (l r : Digest) := [0x52,2] ++ (word l ++ word r)

theorem leaf_inj {a b : Tree} {u v : Bytes} {x y : Digest}
    (h : leafHash a u x = leafHash b v y) : a = b ∧ u = v ∧ x = y := by
  have len := congrArg List.length h
  simp [leafHash,word] at len
  simp only [leafHash,List.cons_append,List.nil_append,List.cons.injEq] at h
  have e := h.2.2
  have t : u = v := by simpa [len] using congrArg (List.take v.length) e
  subst v
  exact ⟨tag_inj h.2.1,rfl,word_inj (List.append_cancel_left e)⟩

theorem parent_inj {a b x y : Digest}
    (h : parentHash a b = parentHash x y) : a = x ∧ b = y := by
  simp only [parentHash,List.append_cancel_left_eq] at h
  have e : word a = word x := by
    simpa [word] using congrArg (List.take 32) h
  rw [e] at h
  exact ⟨word_inj e, word_inj (List.append_cancel_left h)⟩

/-- Semantic and opening absorptions have different framing. -/
def record (tag : ℕ) (p : Bytes) := tag :: (le 4 p.length ++ p)
def absorb (w : Digest) (r : ℕ) (p : Bytes) := word w ++ [0,160+r] ++ p

inductive Call where
  | leaf (b : Tree) (p : Bytes) (salt : Digest) (len : 32 < p.length)
  | parent (l r : Digest)
  | seed (dom : Bytes) (id : Digest) (pub : Bytes) (root : Digest)
  | semantic (w : Digest) (r tag : ℕ) (p : Bytes) (len : p.length % 20 = 0 ∨ p.length = 32)
  | opening (dom : Bytes) (variant : ℕ) (w : Digest) (len : dom.length = 24 ∨ dom.length = 27)
  | row (w : Digest) (r : ℕ) (p : Bytes) (len : p.length = 0 ∨ 24 < p.length)
  | derive (w : Digest) (tag : ℕ) (suffix : Bytes) (len : suffix.length ≤ 2)

def key : Call → Bytes
  | .leaf b p s _ => leafHash b p s
  | .parent l r => parentHash l r
  | .seed dom id pub root => dom ++ [1] ++ word id ++ le 4 pub.length ++ pub ++ word root
  | .semantic w r t p _ => absorb w r (record t p)
  | .opening dom variant w _ => dom ++ [variant] ++ word w
  | .row w r p _ => absorb w r (le 4 p.length ++ p)
  | .derive w tag suffix _ => word w ++ [tag] ++ suffix

theorem internal_key (k : Call) : internal (key k) := by
  cases k <;> simp only [internal,key,leafHash,parentHash,word,absorb,record,
    List.length_append,List.length_cons,List.length_nil,le_length] <;> omega

/-- Upper envelope of prove_inner on the three layouts. The pair gives
the row and the maximum number of digests, including absorb and advance.
Commitments intervene before 0, 4 and 33. The guard follows 35. -/
def phases (cols : ℕ) : List (ℕ × ℕ) :=
  ((List.range 27).map fun i => (i,3)) ++
  [(27,34),(30,2*cols),(31,3),(32,4),(33,4),(34,17),(35,3),(49,3)] ++
  ((List.range 6).map fun i => (50+i,3))

theorem block_budget (cols : ℕ) (hc : cols ≤ 30) :
    2 + ((phases cols).map Prod.snd).sum ≤ 512 := by
  have sum (n j : ℕ) :
      (((List.range n).map fun i => (j+i,3)).map Prod.snd).sum = 3*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih]
      simp; omega
  have first := sum 27 0
  simp only [Nat.zero_add] at first
  simp only [phases,List.map_append,List.sum_append,first,sum,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

variable {m n a q : ℕ} {S H B Z : Type} (h : Lazy.History Bytes radix a)
    (c : Lazy.Circuit Bytes S H B Z radix n m q) (s : Schedule m)

def formatted := ∀ i w k, c.input i w = some k → ∃ call, key call = k

theorem shared (hc : formatted c) : joint h c s = staged h c s := by
  apply joint_eq
  intro i w k hk
  obtain ⟨call,rfl⟩ := hc i w k hk
  exact internal_key call

theorem shared_execution {d : Description} {Ω : Type}
    (finish : List (Option F) → PMF H) (pole : Ω → PMF H) (hc : formatted c) :
    Source.execution (model (d := d) h c s finish pole) (joint h c s) :=
  (shared h c s hc).trans (execution h c s finish pole)

#print axioms shared_execution
#print axioms leaf_inj
#print axioms parent_inj
#print axioms internal_key
#print axioms block_budget
#print axioms shared
end StarkGen.Zk.Prefix.Seeded
