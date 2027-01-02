import StarkGen.FiatShamir.Discharge.AcceptedPaths
import StarkGen.FiatShamir.Discharge.FirstFold

/-! From merged_merkle to the exact leaf inputs in first_fold.
The opening slice starts at the final-message boundary. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

private theorem nested_slice (x : Bytes) (start n i k : ℕ) (bound : i+k ≤ n) :
    slice (slice x start n) i k = slice x (start+i) k := by
  unfold slice
  rw [List.take_drop,List.take_take,min_eq_left bound,← List.take_drop,List.drop_drop]

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

theorem fold_leaves {u : User} {N : ℕ} {fmt : SeedFormat} {t : Trace}
    {e : Fin orderF ≃ F} {log : Log Bytes (GenRaw (genSchedule d reg e))}
    (lift : GenLift d reg fmt e u N t log) (clean : Clean (fun _ _ _ => False) log)
    (roots : GenRoots Bytes (GenRaw (genSchedule d reg e)))
    (a : roots.first.absorbed log .copy) (b : roots.second.absorbed log .theta)
    (f : roots.folded.absorbed log .fold₁)
    (l : Layout) (hl : layout d = some l) (magic x : Bytes)
    (scan : parseAndScan d magic l x = some ())
    (qs : List ℕ) (w : StarkGen.IOP.Coins c D₀ excluded)
    (order : qs = List.ofFn (fun j => idx (d := depthOf d reg)
      (StarkGen.IOP.index c D₀ excluded w j)))
    (run : mergedMerkle d l x qs (roots.first.digest,roots.second.digest)
      roots.folded.digest (fun k => t.lookup k) = some ()) :
    let leaves := genComplete (leafLayout d reg) roots
    let openings := slice x l.openings (l.slot 0-l.openings)
    openings.length = (cfgOf d).q*l.opening ∧
    ∀ j : Fin (cfgOf d).q,
      let v := StarkGen.IOP.index c D₀ excluded w j
      let q := slice openings (j.val*l.opening) l.opening
      leaves.first v = leafInput l 0 q ∧ leaves.second v = leafInput l 1 q ∧
        leaves.folded v.1 = leafInput l 2 q := by
  intro leaves openings
  have slot : l.slot 0-l.openings = (cfgOf d).q*l.opening := by
    rw [(leaf_extents d l hl).2.2.2.2.2,Nat.add_sub_cancel_left]
    rfl
  have size : x.length = l.proofBytes := by
    unfold parseAndScan at scan
    exact (guarded scan).1.2
  have bound : l.openings+(cfgOf d).q*l.opening ≤ l.proofBytes := (layout_extent d l hl).2.2.2
  constructor
  · unfold openings
    rw [slice,List.length_take,List.length_drop,size,slot,min_eq_left (by omega)]
  unfold mergedMerkle at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,r₀,_,r₁,_,r₂,_⟩ := run
  intro j v q
  have lim := Nat.mul_le_mul_right l.opening j.isLt
  rw [Nat.succ_mul] at lim
  have atQ (k : ℕ) : leafInput l k q = leafAt l x k j.val := by
    unfold q openings leafAt
    rw [nested_slice _ _ _ _ _ (by omega)]
  rw [atQ,atQ,atQ]
  have key : (idx (d := depthOf d reg) v,j.val) ∈ mergedKeys qs := by
    rw [order]
    exact merged_key _ j
  have pull {r bs y} (h : Opens (byteLog d fmt t) r bs y) : Opens log r bs y :=
    opens_map (fun k r hk => (lift_tree lift k r hk).mpr) h
  have path : (leafLayout d reg).path v = pathBits (treeLevels d) (idx (d := depthOf d reg) v) :=
    congrArg (pathBits _) (line_index d reg v)
  have half : idx (d := depthOf d reg) v / 4 = v.1.val := by
    unfold idx
    have := v.2.isLt
    omega
  have canon := fun k => canonical_leaves reg hl scan k j
  refine ⟨roots.first.correct clean a ?_ [],roots.second.correct clean b ?_ [],
    roots.folded.correct clean f ?_ []⟩
  · rw [path]
    exact pull (tree_path d fmt t l x qs _ 0 r₀ _ _ key (canon 0))
  · rw [path]
    exact pull (tree_path d fmt t l x qs _ 1 r₁ _ _ key (canon 1))
  · have h := pull (tree_path d fmt t l x qs _ 2 r₂ _ _ key (canon 2))
    rw [show leafNumber 2 (idx (d := depthOf d reg) v) = v.1.val from half] at h
    exact h

#print axioms fold_leaves
end StarkGen.FiatShamir.Discharge.Rust
