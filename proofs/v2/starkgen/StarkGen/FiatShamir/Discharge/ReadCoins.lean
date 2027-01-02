import StarkGen.FiatShamir.Discharge.Reader

/-! Reading the prefix at a slot uses one entry per block and one
coordinate per earlier round. The current reply plays no role. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange (Cell)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

theorem frame_coin (cs : List (Cell X₀)) (w : StarkGen.IOP.Coins c D₀ excluded)
    (s : Slot (cfgOf d).n (cfgOf d).f) (p : GenRoot Bytes X₀) (seen : frame s.stage s.num cs = some p)
    (coin : CoinsAt d reg (genGrouped (packing d reg)) s p.answer.2 w) :
    match s with
    | .block i _ _ => w i = readTape d reg cs i
    | .sem j => (w .masked : Fin (cfgOf d).n → F) j = (readTape d reg cs .masked) j
    | .fin j => (w .finalRounds : Fin (cfgOf d).f → F) j = (readTape d reg cs .finalRounds) j := by
  cases s with
  | block i hm hf =>
    change frame i 0 cs = some p at seen
    change genGrouped (packing d reg) i p.answer.2 = some (w i) at coin
    have h : w i = drawAt d reg cs i 0 := by
      rw [drawAt,seen,Option.bind_some,coin]
      rfl
    cases i <;> first | exact h | contradiction
  | sem j =>
    change frame .masked j.val cs = some p at seen
    obtain ⟨y,h,e⟩ := coin
    change _ = (drawAt d reg cs .masked j.val : Fin (cfgOf d).n → F) j
    rw [drawAt,seen,Option.bind_some,h]
    exact e.symm
  | fin j =>
    change frame .finalRounds j.val cs = some p at seen
    obtain ⟨y,h,e⟩ := coin
    change _ = (drawAt d reg cs .finalRounds j.val : Fin (cfgOf d).f → F) j
    rw [drawAt,seen,Option.bind_some,h]
    exact e.symm

theorem past_coins (cs : List (Cell X₀)) (w : StarkGen.IOP.Coins c D₀ excluded)
    (i : Test) (seen : ∀ s : Slot (cfgOf d).n (cfgOf d).f, s.stage.ctorIdx < i.ctorIdx →
      ∃ p : GenRoot Bytes X₀, frame s.stage s.num cs = some p ∧
        CoinsAt d reg (genGrouped (packing d reg)) s p.answer.2 w) :
    CoinsBefore c i w (readTape d reg cs) := by
  intro j hj
  by_cases hm : j = .masked
  · subst j
    funext k
    obtain ⟨p,h,e⟩ := seen (.sem k) hj
    exact frame_coin d reg cs w (.sem k) p h e
  by_cases hf : j = .finalRounds
  · subst j
    funext k
    obtain ⟨p,h,e⟩ := seen (.fin k) hj
    exact frame_coin d reg cs w (.fin k) p h e
  obtain ⟨p,h,e⟩ := seen (.block j hm hf) hj
  exact frame_coin d reg cs w (.block j hm hf) p h e

#print axioms frame_coin
#print axioms past_coins
end StarkGen.FiatShamir.Discharge.Rust
