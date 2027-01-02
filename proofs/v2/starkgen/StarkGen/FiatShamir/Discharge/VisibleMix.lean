import StarkGen.FiatShamir.Discharge.Visible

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
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
local notation "SlotD" => Challenge d
local notation "CoinsD" => StarkGen.IOP.Coins c D₀ excluded

theorem visible_mix {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {cs : List (Cell X₀)} {s : SlotD} (h : Visible d reg roots a w cs s) (fmt : SeedFormat)
    (js jf : ℕ) (sem : 0 < js → 5 ≤ s.stage.ctorIdx ∧ 5+js ≤ rank s+1)
    (fin : 0 < jf → 14 ≤ s.stage.ctorIdx ∧ d.shape.n+13+jf ≤ rank s+1) :
    let r := s.stage.ctorIdx
    let T := genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)
    let U := full d reg (leafLayout d reg) (representative d reg fmt cs)
    mixAt c r js jf T U = U := by
  apply mix_packet d reg s.stage.ctorIdx js jf a (payloadAt cs) w (readTape d reg cs)
    roots (representative d reg fmt cs).roots
  · obtain ⟨p,hp,m,_⟩ := h (blockSlot .copy) (Nat.zero_le _)
    change frame .copy 0 cs = some p at hp
    simp only [representative,hp,Option.getD_some]
    exact m.2.1 rfl
  · intro le
    have bound : rank (d := d) (blockSlot .theta) ≤ rank s := by
      change 1 ≤ _
      unfold rank baseRank
      split <;> omega
    obtain ⟨p,hp,m,_⟩ := h _ bound
    change frame .theta 0 cs = some p at hp
    simp only [representative,hp,Option.getD_some]
    exact m.2.2.1 rfl
  · intro le
    have bound : rank (d := d) (blockSlot .fold₁) ≤ rank s := by
      change d.shape.n+9 ≤ _
      unfold rank baseRank
      split <;> omega
    obtain ⟨p,hp,m,_⟩ := h _ bound
    change frame .fold₁ 0 cs = some p at hp
    simp only [representative,hp,Option.getD_some]
    exact m.2.2.2 rfl
  · exact visible_block d reg h
  · exact visible_coins d reg h
  · exact fun k => (sem k).1
  · exact fun k => (fin k).1
  · intro k hk
    have := (sem (by omega)).2
    exact seen_payload d reg (h (.sem k) (by rw [rank_sem]; omega))
  · intro k hk
    have := (fin (by omega)).2
    exact seen_payload d reg (h (.fin k) (by rw [rank_fin]; omega))
  · intro k hk
    have := (sem (by omega)).2
    have lt : rank (d := d) (.sem k) < rank s := by rw [rank_sem]; omega
    obtain ⟨p,hp,_,hc⟩ := h _ lt.le
    exact frame_coin d reg cs w (.sem k) p hp (hc lt)
  · intro k hk
    have := (fin (by omega)).2
    have lt : rank (d := d) (.fin k) < rank s := by rw [rank_fin]; omega
    obtain ⟨p,hp,_,hc⟩ := h _ lt.le
    exact frame_coin d reg cs w (.fin k) p hp (hc lt)

#print axioms visible_mix
end StarkGen.FiatShamir.Discharge.Rust
