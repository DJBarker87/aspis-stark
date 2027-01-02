import StarkGen.FiatShamir.Discharge.VisibleMix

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

def candidate (pub : List Bytes) (roots : GenRoots Bytes X₀) (leaves : GenLeaves I Bytes)
    (w : StarkGen.IOP.Coins c D₀ excluded) (a : Test → ℕ → Bytes) : GenSubmission d reg Bytes X₀ :=
  ⟨publicValue d pub.flatten, publicBit pub.flatten, AdjoinRoot.root quintic, w, roots, leaves,
    packet d reg a w⟩

theorem visible_agree {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {cs : List (Cell X₀)} {s : SlotD} (h : Visible d reg roots a w cs s)
    (fmt : SeedFormat) (pub : List Bytes)
    (hp : slice (a .copy 0) (seedPrefix d fmt).length (publicBytes d) = pub.flatten) :
    Agree d reg (leafLayout d reg) s
      (candidate d reg pub roots (genComplete (leafLayout d reg) roots) w a)
      (representative d reg fmt cs) := by
  have eq := visible_block d reg h .copy (Nat.zero_le _)
  rw [eq] at hp
  refine ⟨?_,?_,rfl,?_⟩
  · exact congrArg (publicValue d) hp.symm
  · exact congrArg publicBit hp.symm
  have before := visible_coins d reg h
  cases s with
  | block i hm hf =>
    refine ⟨visible_mix d reg h fmt (semBefore c i.ctorIdx) 0 ?_ (by omega),before⟩
    unfold semBefore
    split
    · rename_i le
      rw [rank_block,baseRank,ite_eq_right (not_le.mpr le)]
      change 0 < d.shape.n → 5 ≤ i.ctorIdx ∧ 5+d.shape.n ≤ _
      omega
    · omega
  | sem j =>
    refine ⟨visible_mix d reg h fmt (j.val+1) 0 ?_ (by omega),before,?_⟩
    · rw [rank_sem]
      exact fun _ => ⟨le_rfl,by omega⟩
    · intro k hk
      have lt : rank (d := d) (.sem k) < rank (d := d) (.sem j) :=
        Nat.add_lt_add_left hk 5
      obtain ⟨p,seen,_,coin⟩ := h _ lt.le
      exact frame_coin d reg cs w (.sem k) p seen (coin lt)
  | fin j =>
    refine ⟨visible_mix d reg h fmt (cfgOf d).n (j.val+1) ?_ ?_,before,?_⟩
    · rw [rank_fin]
      change 0 < d.shape.n → 5 ≤ 14 ∧ 5+d.shape.n ≤ _
      omega
    · rw [rank_fin]
      exact fun _ => ⟨le_rfl,by omega⟩
    · intro k hk
      have lt : rank (d := d) (.fin k) < rank (d := d) (.fin j) :=
        Nat.add_lt_add_left hk _
      obtain ⟨p,seen,_,coin⟩ := h _ lt.le
      exact frame_coin d reg cs w (.fin k) p seen (coin lt)

#print axioms candidate
#print axioms visible_agree
end StarkGen.FiatShamir.Discharge.Rust
