import StarkGen.FiatShamir.Discharge.Paths

/-! Grouped openings at exactly the three roots absorbed by the book. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem merged_key {n : ℕ} (q : Fin n → ℕ) (j : Fin n) :
    (q j,j.val) ∈ mergedKeys (List.ofFn q) := by
  unfold mergedKeys
  rw [List.mem_mergeSort]
  have h : j.val < (List.ofFn q).zipIdx.length := by simp
  simpa using List.getElem_mem h

theorem completed_open {X : Type} {l : Log Bytes X} {bad : Fault Bytes X}
    (ok : Clean bad l) {i : Test} {r : GenRoot Bytes X} (a : r.absorbed l i)
    {bs : List Bool} {v : Bytes} (h : Opens l r.digest bs v) :
    Opens l r.digest bs (r.value bs []) := by
  unfold GenRoot.value
  rw [authenticated ok a (by simp [refs]) h]
  exact h

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

theorem paths_completed {u : User} {N : ℕ} {fmt : SeedFormat} {t : Trace}
    {e : Fin orderF ≃ F} {l : Log Bytes (GenRaw (genSchedule d reg e))}
    (lift : GenLift d reg fmt e u N t l) (ok : Clean (fun _ _ _ => False) l)
    (roots : GenRoots Bytes (GenRaw (genSchedule d reg e)))
    (a : roots.first.absorbed l .copy) (b : roots.second.absorbed l .theta)
    (f : roots.folded.absorbed l .fold₁)
    (layout : Layout) (x : Bytes) (qs : List ℕ) (w : StarkGen.IOP.Coins c D₀ excluded)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg)
      (StarkGen.IOP.index c D₀ excluded w j)))
    (canon : ∀ k < 3, ∀ j : Fin (cfgOf d).q, leaf d (leafAt layout x k j.val))
    (run : mergedMerkle d layout x qs (roots.first.digest,roots.second.digest)
      roots.folded.digest (fun k => t.lookup k) = some ()) :
    GenPaths D₀ excluded w (leafLayout d reg) roots (genComplete (leafLayout d reg) roots) l := by
  unfold mergedMerkle at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,r₀,_,r₁,_,r₂,_⟩ := run
  refine ⟨a,b,f,?_⟩
  intro j i
  have key : (idx i,j.val) ∈ mergedKeys qs := by
    rw [order]
    exact merged_key _ j
  have pull {r bs v} (h : Opens (byteLog d fmt t) r bs v) : Opens l r bs v :=
    opens_map (fun k r hk => (lift_tree lift k r hk).mpr) h
  have path : (leafLayout d reg).path i = pathBits (treeLevels d) (idx i) :=
    congrArg (pathBits _) (line_index d reg i)
  have half : idx i / 4 = i.1.val := by
    unfold idx
    have := i.2.isLt
    omega
  refine ⟨completed_open ok a (v := leafAt layout x 0 j.val) ?_,
    completed_open ok b (v := leafAt layout x 1 j.val) ?_,
    completed_open ok f (v := leafAt layout x 2 j.val) ?_⟩
  · rw [path]
    exact pull (tree_path d fmt t layout x qs _ 0 r₀ _ _ key (canon 0 (by decide) j))
  · rw [path]
    exact pull (tree_path d fmt t layout x qs _ 1 r₁ _ _ key (canon 1 (by decide) j))
  · have h := pull (tree_path d fmt t layout x qs _ 2 r₂ _ _ key (canon 2 (by decide) j))
    rw [show leafNumber 2 (idx i) = i.1.val from half] at h
    exact h

#print axioms merged_key
#print axioms paths_completed
end StarkGen.FiatShamir.Discharge.Rust
