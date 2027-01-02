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
  {st : ℕ → Digest} {body records : ℕ → Bytes} {sample : ℕ → F} {ids : ℕ → Fin N}
  (steps : semSteps v st body sample records ids)

include ok scope

theorem prefix_seed {root : Digest}
    (prod : Produced v i (p ++ octets root) state) (key : isSeed d fmt (p ++ octets root))
    (first : roots.first = rootEntry v i (p ++ octets root) 0 root)
    (payload : a .copy 0 = p ++ octets root)
    (coin : slotValue d reg (v.calls i).2 (v.noise i) w (blockSlot .copy)) :
    PrefixAt d reg v roots a w state 1 := by
  have len := key.1
  rw [List.length_append,octets_length] at len
  have hk := parse_seed reg scope fmt key
  rw [show seedLenOf d fmt - 32 = p.length by omega,digest_suffix] at hk
  apply prefix_cell d reg v ok roots a w scope (blockSlot .copy) 0 root prod hk
    (.seed key) _ _ coin
  · intro s h
    exact (Nat.not_lt_zero _ h).elim
  · exact ⟨payload,fun _ => by rw [first]; exact ⟨rfl,rfl⟩,
      (fun h => by cases h),fun h => by cases h⟩

include steps

omit ok in
theorem prefix_empty_row {r : ℕ} (hr : r < 2*d.shape.n+7)
    (h : PrefixAt d reg v roots a w (st r) n)
    (avoid : ∀ s : Challenge d, ¬ ((semStage d r).1 = s.stage ∧ (semStage d r).2 = s.num)) :
    PrefixAt d reg v roots a w (st (r+1)) n := by
  obtain ⟨hp,prod,adv,_⟩ := steps r hr
  have path := prefix_skip d reg v roots a w h (.semantic _ _ _ (record_frame hp _))
    prod (sem_key (reg := reg) scope hp) avoid
  exact prefix_advance d reg v roots a w scope path (p := []) (by simp) adv

theorem prefix_semantic (s : Challenge d) {r : ℕ} (hr : r < 2*d.shape.n+7)
    (stage : semStage d r = (s.stage,s.num))
    (ne : s.stage ≠ .copy) (le : s.stage.ctorIdx ≤ Test.masked.ctorIdx)
    (h : PrefixAt d reg v roots a w (st r) (rank s))
    (payload : a s.stage s.num = body r)
    (second : s.stage = .theta → roots.second =
      rootEntry v (ids r) (semanticInput (st r) r (records r)) (st r)
        (if r = 4 then digest (body r) 0 else 0))
    (coin : slotValue d reg (v.calls (ids r)).2 (v.noise (ids r)) w s) :
    PrefixAt d reg v roots a w (st (r+1)) (rank s+1) := by
  obtain ⟨hp,prod,adv,_⟩ := steps r hr
  have hk := sem_key (reg := reg) (fmt := fmt) (s := st r) scope hp
  rw [stage] at hk
  have path := prefix_step d reg v ok roots a w scope s (st r) _ h
    (.semantic _ _ _ (record_frame hp _)) prod hk
  apply prefix_advance d reg v roots a w scope (path _ coin) (p := []) (by simp) adv
  refine ⟨?_,fun e => (ne e).elim,fun e => ?_,fun e => ?_⟩
  · rw [cutBody,ite_eq_right ne,ite_eq_left (le.trans (by decide : Test.masked.ctorIdx ≤ Test.ood.ctorIdx))]
    exact payload.trans (semantic_drop _ hp).symm
  · rw [second e]
    exact ⟨rfl,rfl⟩
  · rw [e] at le
    exact (by decide : ¬ Test.fold₁.ctorIdx ≤ Test.masked.ctorIdx) le |>.elim

omit ok in
theorem prefix_copy_rows (h : PrefixAt d reg v roots a w (st 0) 1) (k : ℕ) (hk : k ≤ 4) :
    PrefixAt d reg v roots a w (st k) 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply prefix_empty_row d reg v roots a w scope steps (by omega) (ih (by omega))
    intro s
    have stage : semStage d k = (.copy,1+k) := by simp [semStage,show k ≤ 3 by omega]
    rw [stage]
    cases s <;> simp [Slot.stage,Slot.num]

omit ok in
theorem prefix_equality_rows (h : PrefixAt d reg v roots a w (st 6) 3) (k : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ d.shape.n+5) : PrefixAt d reg v roots a w (st k) 3 := by
  induction k,lo using Nat.le_induction with
  | base => exact h
  | succ k lo ih =>
    apply prefix_empty_row d reg v roots a w scope steps (by omega) (ih (by omega))
    intro s
    have stage : semStage d k = (.equality,k-5) := by
      unfold semStage
      dsimp only
      split_ifs <;> first | rfl | omega
    rw [stage]
    cases s <;> simp [Slot.stage,Slot.num]
    omega

#print axioms prefix_seed
#print axioms prefix_empty_row
#print axioms prefix_semantic
#print axioms prefix_copy_rows
#print axioms prefix_equality_rows
end StarkGen.FiatShamir.Discharge.Rust
