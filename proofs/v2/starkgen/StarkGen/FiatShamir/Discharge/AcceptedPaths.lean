import StarkGen.FiatShamir.Discharge.LeafTag

/-! Every proof accepted with the trace lookup oracle supplies the
three paths for each query. This part requires no random-oracle
assumption. Grouped paths then use the lift and the absorbed roots. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {d : Description} (reg : Registered d) {magic x : Bytes}
  {pub : List Bytes} {t : Trace} {id : Digest}

theorem accepts_paths (hd : Registered d) (h : Accepts d id magic pub x t) :
    ∃ l qs r, layout d = some l ∧ parseAndScan d magic l x = some () ∧
      verifyReport d id magic pub x (fun k => t.lookup k) = some r ∧
      checkedRows d (seed d id pub) atTableG l pub x (fun k => t.lookup k) = some (qs,r) ∧
      ∀ (j : Fin (cfgOf d).q) (u : ℕ), (u,j.val) ∈ mergedKeys qs →
        let log := byteLog d (.bound id) t
        let bs := pathBits (treeLevels d)
        Opens log r.first (bs u) (leafAt l x 0 j.val) ∧
        Opens log r.second (bs u) (leafAt l x 1 j.val) ∧
        Opens log r.folded (bs (u/4)) (leafAt l x 2 j.val) := by
  obtain ⟨r,hr⟩ := accepts_report h
  obtain ⟨l,qs,hl,hs,hc,hm⟩ := verified hr
  refine ⟨l,qs,r,hl,hs,hr,hc,?_⟩
  unfold mergedMerkle at hm
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hm
  obtain ⟨_,_,_,a,_,b,_,f,_⟩ := hm
  intro j u key
  exact ⟨tree_path d (.bound id) t l x qs _ 0 a _ _ key (canonical_leaves hd hl hs 0 j),
    tree_path d (.bound id) t l x qs _ 1 b _ _ key (canonical_leaves hd hl hs 1 j),
    tree_path d (.bound id) t l x qs _ 2 f _ _ key (canonical_leaves hd hl hs 2 j)⟩

local notation "c" => cfgOf d
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

theorem verified_paths {u : User} {N : ℕ} {fmt : SeedFormat}
    {e : Fin orderF ≃ F} {log : Log Bytes (GenRaw (genSchedule d reg e))}
    (lift : GenLift d reg fmt e u N t log) (ok : Clean (fun _ _ _ => False) log)
    {start : Bytes → Hash → Option Digest} {table : TableWeight} {r : Receipt}
    (report : verifyWith d start table magic pub x (fun k => t.lookup k) = some r)
    (roots : GenRoots Bytes (GenRaw (genSchedule d reg e)))
    (a : roots.first.absorbed log .copy) (b : roots.second.absorbed log .theta)
    (f : roots.folded.absorbed log .fold₁)
    (h₀ : r.first = roots.first.digest) (h₁ : r.second = roots.second.digest)
    (h₂ : r.folded = roots.folded.digest) (w : StarkGen.IOP.Coins c D₀ excluded)
    (order : ∀ l qs, layout d = some l → checkedRows d start table l pub x (fun k => t.lookup k) =
        some (qs,r) → qs = List.ofFn (fun j => idx (d := depthOf d reg)
          (StarkGen.IOP.index c D₀ excluded w j))) :
    GenPaths D₀ excluded w (leafLayout d reg) roots (genComplete (leafLayout d reg) roots) log := by
  obtain ⟨l,qs,hl,hs,hc,hm⟩ := verified report
  rw [h₀,h₁,h₂] at hm
  exact paths_completed d reg lift ok roots a b f l x qs w (order _ _ hl hc)
    (fun k _ j => canonical_leaves reg hl hs k j) hm

#print axioms accepts_paths
#print axioms verified_paths
end StarkGen.FiatShamir.Discharge.Rust
