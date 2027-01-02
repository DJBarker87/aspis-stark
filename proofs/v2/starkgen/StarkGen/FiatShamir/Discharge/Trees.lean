import StarkGen.FiatShamir.Discharge.ProofBytes

/-! Merged Merkle verification. The lookup oracle is fixed for the whole
trace. The two equal-capacity slots share the same sorted indices and
consume siblings at the same positions. We check their roots separately. -/

open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Payload (word quinticBasis limbs)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def leafInput (l : Layout) (tree : ℕ) (q : Bytes) : Bytes :=
  let endLeaves := l.c1Leaf+l.c2Leaf
  match tree with
  | 0 => [16,113] ++ q.take l.c1Leaf ++ slice q endLeaves 32
  | 1 => [16,241] ++ slice q l.c1Leaf l.c2Leaf ++ slice q (endLeaves+32) 32
  | _ => [16,114] ++ slice q (endLeaves+64) 192

abbrev Node := ℕ × Digest

/-- Sort by original query index, then position in the proof, before
dropping the two low bits for the folded tree. -/
def mergedKeys (qs : List ℕ) : List (ℕ × ℕ) :=
  qs.zipIdx.mergeSort fun a b => decide (256*a.1+a.2 ≤ 256*b.1+b.2)

def leafAt (l : Layout) (x : Bytes) (tree i : ℕ) :=
  leafInput l tree (slice x (l.openings+i*l.opening) l.opening)

def leafNumber (tree u : ℕ) := if tree = 2 then u/4 else u

def collectLeaves (l : Layout) (x : Bytes) (tree : ℕ) (hash : Hash) :
    List (ℕ × ℕ) → List Node → Option (List Node)
  | [], acc => some acc.reverse
  | (u,i)::ks, acc => do
    let key := leafNumber tree u
    let v ← hash (leafAt l x tree i)
    match acc with
    | (prev,w) :: _ =>
      if prev = key then
        guard (w = v)
        collectLeaves l x tree hash ks acc
      else
        guard (prev < key)
        collectLeaves l x tree hash ks ((key,v)::acc)
    | [] => collectLeaves l x tree hash ks [(key,v)]

def mergeLeaves (l : Layout) (x : Bytes) (qs : List ℕ) (tree : ℕ) (hash : Hash) :=
  collectLeaves l x tree hash (mergedKeys qs) []

def sibling (i : ℕ) (a : Digest) (rest : List Node) (nodes : Bytes) :
    Option (Digest × Digest × List Node × Bytes) := do
  guard (32 ≤ nodes.length)
  let sib := digest nodes 0
  if i%2 = 0 then pure (a,sib,rest,nodes.drop 32)
  else pure (sib,a,rest,nodes.drop 32)

def children (i : ℕ) (a : Digest) (rest : List Node) (nodes : Bytes) :
    Option (Digest × Digest × List Node × Bytes) :=
  match rest with
  | (j,b)::more =>
    if i/2 = j/2 then some (a,b,more,nodes) else sibling i a rest nodes
  | [] => sibling i a rest nodes

/-- One level, with unconsumed node bytes as the second result. -/
def parentLevel (hash : Hash) : ℕ → List Node → Bytes → Option (List Node × Bytes)
  | _, [], nodes => some ([],nodes)
  | 0, _::_, _ => none
  | fuel+1, (i,a)::rest, nodes => do
    let (left, right, tail, rem) ← children i a rest nodes
    let v ← hash (branch left right)
    let (ps, unused) ← parentLevel hash fuel tail rem
    return ((i/2,v)::ps, unused)

def walkTree (d : Description) (l : Layout) (x : Bytes) (qs : List ℕ) (root : Digest)
    (tree : ℕ) (hash : Hash) : Option Digest := do
  let levels := d.shape.n + d.protocol.logBlowup - 2
  let leaves ← mergeLeaves l x qs tree hash
  guard (!leaves.isEmpty && leaves.all fun v => decide (v.1 < 2^levels))
  let nodes := slice x (l.slot tree) (l.slot (tree+1)-l.slot tree)
  let (top, unused) ← (List.range levels).foldlM (fun acc _ =>
    parentLevel hash acc.1.length acc.1 acc.2) (leaves,nodes)
  guard (top = [(0,root)] ∧ unused.all (· == 0) = true)
  return root

def mergedMerkle (d : Description) (l : Layout) (x : Bytes) (qs : List ℕ)
    (roots : Digest × Digest) (folded : Digest) (hash : Hash) : Option Unit := do
  guard (d.slotNodes.1 = d.slotNodes.2.1)
  let _ ← walkTree d l x qs roots.1 0 hash
  let _ ← walkTree d l x qs roots.2 1 hash
  let _ ← walkTree d l x qs folded 2 hash

/-- An equal-index pair must authenticate the same digest even if the
two proof slices differ. -/
theorem leaf_binding {X : Type} {l : Log Bytes X} {bad : Fault Bytes X}
    (ok : Clean bad l) {a b : Bytes} {v : Digest} {r s : X}
    (ha : (Key.leaf a, v, r) ∈ l) (hb : (Key.leaf b, v, s) ∈ l) : a = b :=
  Key.leaf.inj (binding ok ha hb rfl)

#print axioms mergedMerkle
#print axioms leaf_binding

end StarkGen.FiatShamir.Discharge.Rust
