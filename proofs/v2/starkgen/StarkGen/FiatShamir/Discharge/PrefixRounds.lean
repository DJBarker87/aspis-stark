import StarkGen.FiatShamir.Discharge.PrefixSemantic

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
include steps in
theorem prefix_masked (prod : Produced v j x (st 0)) (key : isSeed d fmt x)
    (payload : ∀ k, a .masked k = body (d.shape.n+7+k))
    (coin : ∀ k : Fin d.shape.n,
      sample (d.shape.n+7+k.val) = (w .masked : Fin (cfgOf d).n → F) k)
    (h : PrefixAt d reg v roots a w (st (d.shape.n+7)) 5)
    (k : ℕ) (hk : k ≤ d.shape.n) :
    PrefixAt d reg v roots a w (st (d.shape.n+7+k)) (5+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    let r := d.shape.n+7+k
    let t : Fin d.shape.n := ⟨k,hk⟩
    have stage : semStage d r = (.masked,k) := by
      unfold semStage
      dsimp only
      split_ifs <;> first | omega | simp [r]
    have hc := (masked_draw v ok scope steps prod key t).trans (coin t)
    exact prefix_semantic d reg v ok roots a w scope steps (.sem t) (r := r)
      (by omega) stage (by simp only [Slot.stage]; decide) le_rfl (ih (by omega)) (payload k)
      (by intro e; cases e) hc

theorem prefix_ood {claims : Bytes} {pts : List (F × F)}
    (h : PrefixAt d reg v roots a w state (d.shape.n+5))
    (hp : parseRecord d (2*d.shape.n+7) p = some claims)
    (prod : Produced v i (semanticInput state (2*d.shape.n+7) p) (v.offers i))
    (coin : ∀ k : Fin d.protocol.oodPoints, outsideDraw excluded ordinarySampleF
      d.protocol.oodMaxAttempts ((v.calls i).2 .ood k) =
        some ((w .ood : Fin (cfgOf d).k → Outside excluded) k))
    (payload : a .ood 0 = claims)
    (run : sampleOOD d state (2*d.shape.n+7) p (fun x => z.lookup x) = some (next,pts)) :
    PrefixAt d reg v roots a w next (d.shape.n+6) := by
  have stage : semStage d (2*d.shape.n+7) = (.ood,0) := by
    unfold semStage
    dsimp only
    split_ifs <;> first | rfl | omega
  have hk := sem_key (reg := reg) (fmt := fmt) (s := state) scope hp
  rw [stage] at hk
  have current := prefix_step d reg v ok roots a w scope (blockSlot .ood) state _ h
    (.semantic _ _ _ (record_frame hp _)) prod hk
    ⟨payload.trans (semantic_drop state hp).symm,(by intro e; cases e),
      (by intro e; cases e),by intro e; cases e⟩ coin
  unfold sampleOOD at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨b,hb,hits,hh,_,_,_,hn,he⟩ := run
  cases Option.some.inj he
  rw [Option.some.inj (hb.symm.trans (lookup_at v prod.1))] at hn
  have hv := reg.1
  simp only [validOk,protocolOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact prefix_advance d reg v roots a w scope current (p := hits.map Prod.snd)
    (by rw [List.length_map,(successful_map hh).1,List.length_range]; omega) hn

#print axioms prefix_masked
#print axioms prefix_ood
end StarkGen.FiatShamir.Discharge.Rust
