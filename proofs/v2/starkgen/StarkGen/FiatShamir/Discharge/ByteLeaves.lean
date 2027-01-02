import StarkGen.FiatShamir.Discharge.LeafLayout

/-! The byte extractor sees a list of requests and replies. It uses
the three digest roots and the full trace, without access to the book
or any of the grouped samples. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {X Y : Type} {l : Log Bytes X} {t : Log Bytes Y}

def treeKey : Key Bytes → Prop
  | .leaf _ | .parent _ _ => True
  | _ => False

theorem opens_map (h : ∀ k r, treeKey k → (∃ x, (k,r,x) ∈ l) → ∃ y, (k,r,y) ∈ t)
    {r : Digest} {path : List Bool} {v : Bytes} (op : Opens l r path v) : Opens t r path v := by
  induction path generalizing r with
  | nil =>
    rw [Opens] at op ⊢
    exact h _ _ trivial op
  | cons b path ih =>
    rw [Opens] at op ⊢
    obtain ⟨a,c,x,hx,tail⟩ := op
    obtain ⟨y,hy⟩ := h (.parent a c) r trivial ⟨x,hx⟩
    exact ⟨a,c,y,hy,ih tail⟩

theorem read_eq (r : Digest) (path : List Bool)
    (h : ∀ v, Opens l r path v ↔ Opens t r path v) :
    read l r path [] = read t r path [] := by
  have he : Opens l r path = Opens t r path := funext fun v => propext (h v)
  unfold RO.read
  rw [he]

def byteLog (d : Description) (fmt : SeedFormat) (z : Trace) : Log Bytes Unit :=
  z.map fun e => (parse d fmt e.1, e.2, ())

/-- Equality on every path, including a path where both reads return
the fallback value. Duplicates in the byte trace have no effect. -/
theorem frozen_read {bad : Fault Bytes X} (ok : Clean bad l)
    (root : GenRoot Bytes X) {i : Test} (ha : root.absorbed l i)
    (same : ∀ k r, treeKey k → ((∃ x, (k,r,x) ∈ l) ↔ ∃ y, (k,r,y) ∈ t)) (path : List Bool) :
    root.value path [] = read t root.digest path [] := by
  apply read_eq
  intro v
  constructor
  · apply opens_map
    intro k r hk hx
    apply (same k r hk).mp
    obtain ⟨x,hx⟩ := hx
    obtain ⟨ys,e⟩ := ha
    rw [e]
    exact ⟨x,List.mem_append_right _ (List.mem_cons_of_mem _ hx)⟩
  · intro op
    exact frozen ok ha (by simp [refs]) (opens_map (fun k r hk => (same k r hk).mpr) op)

variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)

def byteLeaves (fmt : SeedFormat) (z : Trace) (a b f : Digest) : GenLeaves I Bytes where
  first u := read (byteLog d fmt z) a ((leafLayout d reg).path u) []
  second u := read (byteLog d fmt z) b ((leafLayout d reg).path u) []
  folded i := read (byteLog d fmt z) f ((leafLayout d reg).foldedPath i) []

theorem complete_bytes {bad : Fault Bytes X} (ok : Clean bad l)
    (fmt : SeedFormat) (z : Trace) (roots : GenRoots Bytes X)
    (a : roots.first.absorbed l .copy) (b : roots.second.absorbed l .theta)
    (f : roots.folded.absorbed l .fold₁)
    (same : ∀ k r, treeKey k → ((∃ x, (k,r,x) ∈ l) ↔ ∃ y, (k,r,y) ∈ byteLog d fmt z)) :
    genComplete (leafLayout d reg) roots =
      byteLeaves d reg fmt z roots.first.digest roots.second.digest roots.folded.digest := by
  unfold genComplete byteLeaves
  congr 1
  · exact funext fun _ => frozen_read ok _ a same _
  · exact funext fun _ => frozen_read ok _ b same _
  · exact funext fun _ => frozen_read ok _ f same _

#print axioms opens_map
#print axioms frozen_read
#print axioms complete_bytes
end StarkGen.FiatShamir.Discharge.Rust
