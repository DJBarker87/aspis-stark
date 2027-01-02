import StarkGen.FiatShamir.Discharge.PrefixRounds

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
include ok scope steps

theorem prefix_challenges {root : Digest}
    (prod : Produced v j (p ++ octets root) (st 0)) (key : isSeed d fmt (p ++ octets root))
    (first : roots.first = rootEntry v j (p ++ octets root) 0 root)
    (second : roots.second = rootEntry v (ids 4)
      (semanticInput (st 4) 4 (records 4)) (st 4) (digest (body 4) 0))
    (copy : a .copy 0 = p ++ octets root) (theta : a .theta 0 = body 4)
    (equal : a .equality 0 = body 5) (mu : a .mu 0 = body (d.shape.n+5))
    (eta : a .eta 0 = body (d.shape.n+6))
    (masked : ∀ k, a .masked k = body (d.shape.n+7+k))
    (wc : ((sample 0,sample 1),sample 2,sample 3) = w .copy) (wt : sample 4 = w .theta)
    (we : ∀ k : Fin d.shape.n, sample (5+k.val) = (w .equality : Fin (cfgOf d).n → F) k)
    (wm : sample (d.shape.n+5) = w .mu) (wh : sample (d.shape.n+6) = w .eta)
    (ws : ∀ k : Fin d.shape.n, sample (d.shape.n+7+k.val) = (w .masked : Fin (cfgOf d).n → F) k) :
    PrefixAt d reg v roots a w (st (2*d.shape.n+7)) (d.shape.n+5) := by
  have hn := (shape_limits reg).1
  have draws := copy_draw v ok scope steps prod key
  have coin : slotValue d reg (v.calls j).2 (v.noise j) w (blockSlot .copy) :=
    (congrArg₂ Prod.mk (congrArg₂ Prod.mk (draws 0) (draws 1))
      (congrArg₂ Prod.mk (draws 2) (draws 3))).trans wc
  have start := prefix_seed d reg v ok roots a w scope prod key first copy coin
  have before := prefix_copy_rows d reg v roots a w scope steps start 4 le_rfl
  have after := prefix_semantic d reg v ok roots a w scope steps (blockSlot .theta)
    (r := 4) (by omega) rfl (by simp [blockSlot,Slot.stage]) (by simp only [blockSlot,Slot.stage]; decide) before theta (fun _ => second)
    ((theta_draw v ok scope steps prod key).trans wt)
  have stage5 : semStage d 5 = (.equality,0) := by
    simp [semStage,show 5 ≤ d.shape.n+4 by omega]
  have eq := prefix_semantic d reg v ok roots a w scope steps (blockSlot .equality)
    (r := 5) (by omega) stage5 (by simp [blockSlot,Slot.stage]) (by simp only [blockSlot,Slot.stage]; decide) after equal (by intro e; cases e)
    (fun k => (equality_draw v ok scope steps prod key k).trans (we k))
  have preMu := prefix_equality_rows d reg v roots a w scope steps eq (d.shape.n+5)
    (by omega) le_rfl
  have stageMu : semStage d (d.shape.n+5) = (.mu,0) := by
    unfold semStage
    dsimp only
    split_ifs <;> first | rfl | omega
  have stageEta : semStage d (d.shape.n+6) = (.eta,0) := by
    unfold semStage
    dsimp only
    split_ifs <;> first | rfl | omega
  have preEta := prefix_semantic d reg v ok roots a w scope steps (blockSlot .mu)
    (r := d.shape.n+5) (by omega) stageMu (by simp [blockSlot,Slot.stage]) (by simp only [blockSlot,Slot.stage]; decide) preMu mu (by intro e; cases e)
    ((mu_draw v ok scope steps prod key).trans wm)
  have preMask := prefix_semantic d reg v ok roots a w scope steps (blockSlot .eta)
    (r := d.shape.n+6) (by omega) stageEta (by simp [blockSlot,Slot.stage]) (by simp only [blockSlot,Slot.stage]; decide) preEta eta (by intro e; cases e)
    ((eta_draw v ok scope steps prod key).trans wh)
  rw [show 2*d.shape.n+7 = d.shape.n+7+d.shape.n by omega,add_comm d.shape.n 5]
  exact prefix_masked d reg v ok roots a w scope steps prod key masked ws preMask _ le_rfl

#print axioms prefix_challenges
end StarkGen.FiatShamir.Discharge.Rust
