import StarkGen.FiatShamir.Discharge.SlotRank
import StarkGen.FiatShamir.Discharge.MixPacket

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

def cutBody (i : Test) (p : Bytes) : Bytes :=
  if i = .copy then p else if i.ctorIdx ≤ Test.ood.ctorIdx then p.drop 39 else p.drop 38

def matchesFrame (roots : GenRoots Bytes X₀) (a : Test → ℕ → Bytes) (s : SlotD)
    (p : GenRoot Bytes X₀) : Prop :=
  a s.stage s.num = cutBody s.stage p.payload ∧
  (s.stage = .copy → SameRoot roots.first p) ∧
  (s.stage = .theta → SameRoot roots.second p) ∧
  (s.stage = .fold₁ → SameRoot roots.folded p)

def Seen (roots : GenRoots Bytes X₀) (a : Test → ℕ → Bytes) (w : CoinsD)
    (cs : List (Cell X₀)) (s : SlotD) (need : Prop) : Prop :=
  ∃ p, frame s.stage s.num cs = some p ∧ matchesFrame d reg roots a s p ∧
    (need → CoinsAt d reg (genGrouped (packing d reg)) s p.answer.2 w)

def Visible (roots : GenRoots Bytes X₀) (a : Test → ℕ → Bytes) (w : CoinsD)
    (cs : List (Cell X₀)) (s : SlotD) : Prop :=
  ∀ t : SlotD, rank t ≤ rank s → Seen d reg roots a w cs t (rank t < rank s)

theorem seen_payload {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {cs : List (Cell X₀)} {s : SlotD} {need : Prop} (h : Seen d reg roots a w cs s need) :
    a s.stage s.num = payloadAt cs s.stage s.num := by
  obtain ⟨p,hp,m,_⟩ := h
  rw [payloadAt,hp]
  exact m.1

theorem visible_coins {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {cs : List (Cell X₀)} {s : SlotD} (h : Visible d reg roots a w cs s) :
    CoinsBefore c s.stage w (readTape d reg cs) := by
  apply past_coins
  intro t ht
  have lt := rank_lt reg ht
  obtain ⟨p,hp,_,coin⟩ := h t lt.le
  exact ⟨p,hp,coin lt⟩

theorem visible_block {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {cs : List (Cell X₀)} {s : SlotD} (h : Visible d reg roots a w cs s)
    (i : Test) (le : i.ctorIdx ≤ s.stage.ctorIdx) :
    a i 0 = payloadAt cs i 0 := by
  have hn : 0 < (cfgOf d).n := (shape_limits reg).1.trans' (by decide : 1 ≤ 8)
  have hf : 0 < (cfgOf d).f := by
    have := (shape_limits reg).1
    change 0 < d.shape.n-4
    omega
  have slot : ∃ t : SlotD, t.stage = i ∧ t.num = 0 := by
    by_cases m : i = .masked
    · exact ⟨.sem ⟨0,hn⟩,m.symm,rfl⟩
    by_cases f : i = .finalRounds
    · exact ⟨.fin ⟨0,hf⟩,f.symm,rfl⟩
    exact ⟨.block i m f,rfl,rfl⟩
  obtain ⟨t,e,k⟩ := slot
  have bound : rank t ≤ rank s := by
    rcases le.lt_or_eq with lt|eq
    · exact (rank_lt reg (s := t) (t := s) (by rw [e]; exact lt)).le
    · unfold rank
      rw [e,k,eq]
      omega
  simpa only [e,k] using seen_payload d reg (h t bound)

#print axioms seen_payload
#print axioms visible_coins
#print axioms visible_block
end StarkGen.FiatShamir.Discharge.Rust
