import StarkGen.FiatShamir.Discharge.Prefix

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain
open V2.Sound.IOP.Sequential (causal)
open V2.Sound.RO.Exchange (Cell)
open V2.Sound.RO.Exchange.Strict.Sequential (readF foldRound quad)

variable (d : Description) (reg : Registered d)
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample (cfgOf d) I) := sample_exists d reg
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
variable (roots : GenRoots Bytes (GenRaw (genSchedule d reg fieldEnum)))
  (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins (cfgOf d) (geometry (cfgOf d) (depthOf d reg)) excluded)
  {i j : Fin N} {x p : Bytes} {b state next : Digest} {n : ℕ}
variable (scope : Scope d)

include ok scope

theorem prefix_open_raw (s : Challenge d) {r : ℕ}
    (hr : r < 96) (hm : openShape d r = some p.length)
    (stage : openStage r = (s.stage,s.num)) (gt : Test.ood.ctorIdx < s.stage.ctorIdx)
    (h : PrefixAt d reg v roots a w state (rank s))
    (f : Produced v i (absorbInput state r p) b)
    (payload : a s.stage s.num = p)
    (folded : s.stage = .fold₁ → roots.folded =
      rootEntry v i (absorbInput state r p) state (if r = 33 then digest p 0 else 0))
    (coin : slotValue d reg (v.calls i).2 (v.noise i) w s) :
    PrefixAt d reg v roots a w b (rank s+1) := by
  have hk := open_key (s := state) (fmt := fmt) (reg := reg) scope hr hm
  rw [stage] at hk
  refine prefix_step d reg v ok roots a w scope s state _ h (.opening _ _ _ hr hm)
    f hk ⟨?_,?_,?_,?_⟩ coin
  · have ne : s.stage ≠ .copy := by
      intro eq
      rw [eq] at gt
      exact (by decide : ¬ Test.ood.ctorIdx < Test.copy.ctorIdx) gt
    rw [cutBody,ite_eq_right ne,ite_eq_right (not_le.mpr gt)]
    exact payload.trans (opening_drop state r p).symm
  · intro eq
    rw [eq] at gt
    exact ((by decide : ¬ Test.ood.ctorIdx < Test.copy.ctorIdx) gt).elim
  · intro eq
    rw [eq] at gt
    exact ((by decide : ¬ Test.ood.ctorIdx < Test.theta.ctorIdx) gt).elim
  · intro eq
    rw [folded eq]
    exact ⟨rfl,rfl⟩

theorem prefix_open (s : Challenge d) {r : ℕ}
    (hr : r < 96) (hm : openShape d r = some p.length)
    (stage : openStage r = (s.stage,s.num)) (gt : Test.ood.ctorIdx < s.stage.ctorIdx)
    (h : PrefixAt d reg v roots a w state (rank s))
    (f : OpenStep v i state r p next)
    (payload : a s.stage s.num = p)
    (folded : s.stage = .fold₁ → roots.folded =
      rootEntry v i (absorbInput state r p) state (if r = 33 then digest p 0 else 0))
    (coin : slotValue d reg (v.calls i).2 (v.noise i) w s) :
    PrefixAt d reg v roots a w next (rank s+1) :=
  prefix_advance d reg v roots a w scope
    (prefix_open_raw d reg v ok roots a w scope s hr hm stage gt h f.1 payload folded coin)
    (p := []) (by simp) f.2

omit ok in
theorem prefix_query_loop {k used : ℕ} {acc xs : List ℕ}
    (c : PrefixAt d reg v roots a w state n)
    (h : queryLoop d (fun x => z.lookup x) k state acc used = some (xs,next)) :
    PrefixAt d reg v roots a w next n := by
  induction k generalizing state acc used with
  | zero =>
    rw [queryLoop] at h
    cases Option.some.inj h
    exact c
  | succ k ih =>
    rw [queryLoop] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,_,u,hn,h⟩ := h
    have path := prefix_advance d reg v roots a w scope c (p := []) (by simp) hn
    split at h
    · cases Option.some.inj h
      exact path
    · exact ih path h

theorem prefix_query {qs : List ℕ}
    (hm : openShape d 34 = some p.length)
    (h : PrefixAt d reg v roots a w state (d.shape.n+10))
    (run : queries (fun x => z.lookup x) state d 34 p = some (qs,next))
    (prod : Produced v i (absorbInput state 34 p) (v.offers i))
    (payload : a .queries 0 = p)
    (coin : chooseOrdered (cfgOf d) d.protocol.queryDraws ((v.calls i).2 .queries (0 : Fin 1)) =
      some (w .queries)) :
    PrefixAt d reg v roots a w next (d.shape.n+11) := by
  have c := prefix_open_raw d reg v ok roots a w scope (blockSlot .queries)
    (by decide) hm rfl (by simp only [blockSlot,Slot.stage]; decide) h prod payload (by intro e; cases e) coin
  unfold queries at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨b,hb,⟨_,_⟩,loop,_,_,he⟩ := run
  cases Option.some.inj he
  rw [Option.some.inj (hb.symm.trans (lookup_at v prod.1))] at loop
  exact prefix_query_loop d reg v roots a w scope c loop

theorem prefix_final {st : ℕ → Digest} {cert : Bytes} {ids : Fin (d.shape.n-4) → Fin N}
    (len : cert.length = 80*(d.shape.n-4))
    (payload : ∀ j, a .finalRounds j = slice cert (80*j) 80)
    (steps : ∀ k : Fin (d.shape.n-4), OpenStep v (ids k) (st k.val) (50+k.val)
      (slice cert (80*k.val) 80) (st (k.val+1)) ∧
      ordinarySampleF (bundleAt v (ids k) ⟨.finalRounds,k,(0 : Fin 1)⟩) =
        (w .finalRounds : Fin (cfgOf d).f → F) k)
    (c : PrefixAt d reg v roots a w (st 0) (d.shape.n+13))
    (j : ℕ) (hj : j ≤ d.shape.n-4) :
    PrefixAt d reg v roots a w (st j) (d.shape.n+13+j) := by
  induction j with
  | zero => exact c
  | succ j ih =>
    have hv := (shape_limits reg).2
    let k : Fin (d.shape.n-4) := ⟨j,hj⟩
    have hm : openShape d (50+j) = some (slice cert (80*j) 80).length := by
      delta openShape
      rw [ite_eq_left (show 50 ≤ 50+j ∧ 50+j < 50+(d.shape.n-4) by omega),final_size len k]
    have stage : openStage (50+j) = (.finalRounds,j) := by
      delta openStage
      rw [ite_eq_left (show 50 ≤ 50+j by omega),Nat.add_sub_cancel_left]
    exact prefix_open d reg v ok roots a w scope (.fin k) (by omega) hm stage (by simp only [Slot.stage]; decide)
      (ih (by omega)) (steps k).1 (payload j) (by intro e; cases e) (steps k).2

#print axioms prefix_open_raw
#print axioms prefix_open
#print axioms prefix_query_loop
#print axioms prefix_query
#print axioms prefix_final
end StarkGen.FiatShamir.Discharge.Rust
