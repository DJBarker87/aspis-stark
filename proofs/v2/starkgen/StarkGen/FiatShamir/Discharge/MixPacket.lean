import StarkGen.FiatShamir.Discharge.MixFields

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

theorem mix_packet (r js jf : ℕ) (a b : Test → ℕ → Bytes) (w y : CoinsD)
    (roots other : GenRoots Bytes X₀)
    (first : SameRoot roots.first other.first)
    (second : 1 ≤ r → SameRoot roots.second other.second)
    (folded : 10 ≤ r → SameRoot roots.folded other.folded)
    (body : ∀ i : Test, i.ctorIdx ≤ r → a i 0 = b i 0)
    (coin : ∀ i : Test, i.ctorIdx < r → w i = y i)
    (js_le : 0 < js → 5 ≤ r) (jf_le : 0 < jf → 14 ≤ r)
    (sm : ∀ k : Fin (cfgOf d).n, k.val < js → a .masked k.val = b .masked k.val)
    (sf : ∀ k : Fin (cfgOf d).f, k.val < jf → a .finalRounds k.val = b .finalRounds k.val)
    (cm : ∀ k : Fin (cfgOf d).n, k.val+1 < js →
      (w .masked : Fin (cfgOf d).n → F) k = (y .masked : Fin (cfgOf d).n → F) k)
    (cf : ∀ k : Fin (cfgOf d).f, k.val+1 < jf →
      (w .finalRounds : Fin (cfgOf d).f → F) k = (y .finalRounds : Fin (cfgOf d).f → F) k) :
    mixAt c r js jf
      (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots))
      (genFill (leafLayout d reg) (packet d reg b y) (genComplete (leafLayout d reg) other)) =
      genFill (leafLayout d reg) (packet d reg b y) (genComplete (leafLayout d reg) other) := by
  have vals (h : 7 ≤ r) : answersOf d a = answersOf d b := by
    unfold answersOf
    rw [body .affineBatch h,body .ood (show 6 ≤ r by omega)]
  have fb (h : 9 ≤ r) : (packet d reg a w).first = (packet d reg b y).first := by
    simp only [packet,StarkGen.IOP.γ,vals (by omega),body .kappa (show 8 ≤ r by omega),
      body .fold₀ h,coin .affineBatch (show 7 < r by omega),coin .kappa h]
    rfl
  apply mix_fields
  · simp only [genFill,fill_base d reg first]
  · simp only [genFill,fill_base d reg first]
  · intro h
    simp only [genFill,fill_helpers d reg (second h)]
  · intro h
    change readF (a .eta 0) 0 = readF (b .eta 0) 0
    rw [body .eta h]
  · intro k hk
    have le := js_le (by omega)
    apply sem_causal _ _ _ _ _ _ _ k
    · rw [body .eta (show 4 ≤ r by omega)]
    · intro j hj
      exact sm j (lt_of_le_of_lt hj hk)
    · intro j hj
      exact cm j (lt_of_le_of_lt hj hk)
  · exact vals
  · intro h
    change readG (a .kappa 0) 0 = readG (b .kappa 0) 0
    rw [body .kappa h]
  · exact fb
  · intro h
    simp only [genFill,fill_folded d reg (folded h)]
  · intro h
    change foldRound ((a .fold₁ 0).drop 32) ((packet d reg a w).first.val.eval (w .fold₀ : G)) =
      foldRound ((b .fold₁ 0).drop 32) ((packet d reg b y).first.val.eval (y .fold₀ : G))
    rw [body .fold₁ h,fb (by omega),coin .fold₀ h]
  · intro h
    change (fun j : StarkGen.IOP.Tail c => readG (a .queries 0) j.val) =
      (fun j => readG (b .queries 0) j.val)
    rw [body .queries h]
  · intro k hk
    have le := jf_le (by omega)
    apply causal k
    · rw [body .finalBatch (show 13 ≤ r by omega),coin .finalBatch le]
    · intro j hj
      rw [sf j (lt_of_le_of_lt hj hk)]
    · intro j hj
      exact congrArg toG (cf j (lt_of_le_of_lt hj hk))

#print axioms mix_packet
end StarkGen.FiatShamir.Discharge.Rust
