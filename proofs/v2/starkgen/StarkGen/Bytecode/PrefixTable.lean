import StarkGen.Bytecode.PrefixHelpers

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {M F K I : Type} [Field M] [Field F] [Algebra M F] [Field K]
local notation "cfg" => cfgOf d
variable (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K) (u : Placement d)
    (z : IOP.Challenges F) (w : IOP.Witness (cfgOf d) M)
local notation "T" => IOP.liftTrace (cfgOf d) D w
local notation "A" => airOf d input bit ξ D (verifierZk d)
local notation "R" => relOf d input bit ξ D (verifierZk d)

theorem term_pair (reg : Registered d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (safe : noPoles d bit T z)
    (p : Pads d M F) (r : IOP.Row cfg) (hr : padding d r = false) (j : Fin 2) :
    let tr := trace (fill (w,helpers bit D u z w) p)
    let e := atPoint input bit ξ tr ((0,0),0,0) 0 0 0 0 (bitPt _ (rowIdx r))
    let f := helperTerm d (beforeTail d e).regs
    f (2*j.val) = helper d bit T (repCoin z j.val) r ∧ f (2*j.val+1) = 0 := by
  intro tr e f
  let g := atPoint input bit ξ tr z 0 0 0 0 (bitPt _ (rowIdx r))
  have eq := helper_agree reg.1 u.ready e g
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ h => h.elim⟩
  have ha : (beforeTail d g).regs u.site.act = regsAt d u.site g u.site.act :=
    u.ready.preserved _ _ (by simp [operands,Site.recOf])
  have hh : (beforeTail d g).regs (u.site.reps.getD j.val default).h =
      regsAt d u.site g (u.site.reps.getD j.val default).h := by
    apply u.ready.preserved
    fin_cases j <;> simp [operands,Site.recOf]
  obtain ⟨a,b,_⟩ := lookup_result bit D u z w input ξ p r reg hm emb safe hr j
  have h := hh.trans a
  unfold f
  rw [eq,eq]
  change (1 - regsAt d u.site g u.site.act) * _ = 0 at b
  fin_cases j <;> simp [helperTerm,u.site.record u.ready.unique,Site.recOf,ha] at h b ⊢ <;>
    simp [h,b]

theorem balanced_table [Fintype F] (hf : Nat.card F = (2^31-1)^5)
    (reg : Registered d) (sc : Scope d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (t : Tape d M F) (c : Coins cfg F)
    (safe : noPoles d bit T c.copy) (hw : IOP.Valid cfg R w) :
    Balanced d input bit ξ t c (helpers bit D u c.copy) w := by
  obtain ⟨_,hn⟩ := table_zero reg.1 reg.2.1 u.ready.unique
  obtain ⟨hl,hh⟩ := shape_slots reg.1 reg.2.1 sc.1 u.ready
  apply balanced_of_rows input bit ξ D reg sc t c
  · intro p r j
    by_cases clean : j.val < width d
    · exact clean_rows input bit ξ D reg sc hm emb w hw _ _ _ _ _ clean
    have hwidth : width d = (cfg).lanes - 2 := by
      rw [width,ite_eq_right hn,tag_count reg.1]
      exact min_eq_right (Nat.sub_le _ _)
    let tr := trace (fill (w,helpers bit D u c.copy w) p)
    let e := atPoint input bit ξ tr c.copy 0 0 0 0 (bitPt _ (rowIdx r))
    change (if padding d r then 0 else (run d e).cs.getD j.val 0) = 0
    cases hr : padding d r
    · have lanes := u.site.lanes u.ready.unique sc.1 hn e
      simp only [tag_count reg.1] at lanes
      have out := lookup_result bit D u c.copy w input ξ p r reg hm emb safe hr
      rcases (show j.val = (cfg).lanes-2 ∨ j.val = (cfg).lanes-2+1 by omega) with h|h
      · rw [h]; exact lanes.2.1.trans (out 0).2.2
      · rw [h]; exact lanes.2.2.trans (out 1).2.2
    · rfl
  · intro p j
    have copy : ∀ i ∈ (layoutOf d bit T).enabled,
        (layoutOf d bit T).src i = (layoutOf d bit T).dst i := by
      intro i hi
      have h := hw.2 i
      simp only [relOf,airOf,hi,ite_true,sub_eq_zero] at h
      exact h
    let k : Fin 2 := ⟨j.val/2, by omega⟩
    have pair := term_pair input bit ξ D u c.copy w reg hm emb safe p
    simp only [airOf]
    rcases (show j.val = 2*k.val ∨ j.val = 2*k.val+1 by dsimp [k]; omega) with h|h
    · refine Eq.trans ?_ (helper_total_zero hf reg hn bit T (repCoin c.copy k.val) copy)
      apply sum_congr rfl
      intro r _
      cases hr : padding d r
      · rw [h]; exact (pair r hr k).1
      · rfl
    · apply sum_eq_zero
      intro r _
      cases hr : padding d r
      · rw [h]; exact (pair r hr k).2
      · rfl

#print axioms term_pair
#print axioms balanced_table
end StarkGen.Zk.Prefix
