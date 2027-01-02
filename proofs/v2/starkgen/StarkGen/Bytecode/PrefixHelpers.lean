import StarkGen.Bytecode.PrefixSolve

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {M F K I : Type} [Field M] [Field F] [Algebra M F] [Field K]
local notation "cfg" => cfgOf d

/-- The two identity loads refer to different ordinary C2 columns. -/
structure Placement (d : Description) where
  site : Site
  ready : Ready d site
  slot : Fin 2 ↪ Helpers (cfgOf d)
  source : ∀ j : Fin 2, ∃ o, d.openingAt o = .identity ∧
    (tags d site.pre).tag (site.reps.getD j.val default).h =
      .col ((cfgOf d).base + (slot j).val) o

variable (bit : ℕ → Bool) (D : IOP.Geometry (cfgOf d) I M F K)
    (u : Placement d) (z : IOP.Challenges F) (w : IOP.Witness (cfgOf d) M)
local notation "T" => IOP.liftTrace (cfgOf d) D w

def noPoles (d : Description) (bit : ℕ → Bool) (t : IOP.BaseTrace (cfgOf d) F)
    (z : IOP.Challenges F) :=
  ∀ j : Fin 2, let a := repCoin z j.val
              ((layoutOf d bit t).guard a.1).eval a.2 ≠ 0

def helpers (c : Helpers cfg) (r : IOP.Row cfg) : F :=
  if h : ∃ j, u.slot j = c then helper d bit T (repCoin z h.choose.val) r else 0

omit [Algebra M F] in
theorem helpers_at (j : Fin 2) :
    helpers bit D u z w (u.slot j) = helper d bit T (repCoin z j.val) := by
  funext r
  have h : ∃ k, u.slot k = u.slot j := ⟨j,rfl⟩
  simp only [helpers,dite_eq_left h,u.slot.injective h.choose_spec]

variable (input : ℕ → F) (ξ : F) (p : Pads d M F) (r : IOP.Row (cfgOf d))
local notation "tr" => trace (fill (w, helpers bit D u z w) p)
local notation "env" => atPoint input bit ξ tr z 0 0 0 0 (bitPt _ (rowIdx r))
local notation "q" => regsAt d u.site env

theorem lookup_result (reg : Registered d) (hm : d.masked = true)
    (emb : D.b = algebraMap M F) (safe : noPoles d bit T z)
    (hr : padding d r = false) (j : Fin 2) :
    let v := helper d bit T (repCoin z j.val) r
    q (u.site.reps.getD j.val default).h = v ∧
    (1 - q u.site.act) * v = 0 ∧ u.site.out d env j.val = 0 := by
  intro v
  have small : ¬ freeRow d (rowIdx r) := occupied ((padding_iff hm r).mp hr)
  have row : RowInputs d r tr T env := by
    refine ⟨?_,rfl,?_⟩
    · intro i
      have hi : i.val < (cfg).n := i.isLt
      simp only [atPoint,Bytecode.termEnv,hi,dite_true]; rfl
    · intro i h
      simp [IOP.liftTrace,trace,liftBase,fill,free,small,emb]
  have ho := observed reg.1 reg.2.1 u.ready row
  obtain ⟨ht,hn⟩ := table_zero reg.1 reg.2.1 u.ready.unique
  have sol := helper_solve reg (pair_data reg.1 reg.2.1 hn) ho (repCoin z j.val) (safe j)
  have val : q (u.site.reps.getD j.val default).h = v := by
    obtain ⟨o,ident,tag⟩ := u.source j
    have h := pre_tracked reg.1 u.ready.unique env (u.site.reps.getD j.val default).h
    rw [tag] at h
    have bound : (cfg).base + (u.slot j).val < (cfg).cols := by
      have h' := (u.slot j).isLt
      omega
    refine h.1.trans ?_
    rw [row.claims,first_row reg.1 r tr h.2 ident bound]
    have hi := (u.slot j).isLt
    simp [trace,fill,free,small,hi,helpers_at,v]
  refine ⟨val,sol.2.1,?_⟩
  have table : d.table u.site.tb = theTable d := by rw [ht]; rfl
  obtain ⟨hl,hc⟩ := lookup_ch reg.1 u.ready env j.val j.isLt
  have coin : (env).ch (2*j.val) = (repCoin z j.val).1 ∧
      (env).ch (2*j.val+1) = (repCoin z j.val).2 := by
    fin_cases j <;> exact ⟨rfl,rfl⟩
  change logupOut (d.table u.site.tb) env _ _ _ _ (q _) (q _) (q _) = 0
  rw [table,hl,hc,coin.1,coin.2,val]
  exact sol.2.2

#print axioms lookup_result
end StarkGen.Zk.Prefix
