import StarkGen.FiatShamir.Discharge.PacketChecks
import StarkGen.FiatShamir.Discharge.ReadCoins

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

private theorem mix_one {X : Type} {a b : X} {p : Prop} [Decidable p]
    (h : p → a = b) : (if p then a else b) = b := by
  split <;> simp_all

theorem mix_fields {cfg : StarkGen.Config} {I₂ B E K : Type} [Field B] [Field E] [Field K]
    {r js jf : ℕ} (T U : StarkGen.IOP.Messages cfg I₂ B E K)
    (base : T.base = U.base) (mask : T.mask = U.mask)
    (helpers : 1 ≤ r → T.helpers = U.helpers)
    (total : 4 ≤ r → T.total = U.total)
    (semantic : ∀ k : Fin cfg.n, k.val < js → T.semantic k = U.semantic k)
    (answers : 7 ≤ r → T.answers = U.answers)
    (inactive : 8 ≤ r → T.inactive = U.inactive)
    (first : 9 ≤ r → T.first = U.first)
    (folded : 10 ≤ r → T.V = U.V)
    (second : 10 ≤ r → T.second = U.second)
    (final : 11 ≤ r → T.final = U.final)
    (certificate : ∀ k : Fin cfg.f, k.val < jf → T.certificate k = U.certificate k) :
    mixAt cfg r js jf T U = U := by
  have hsem : (fun k : Fin cfg.n => if k.val < js then T.semantic k else U.semantic k) =
      U.semantic := funext fun k => mix_one (semantic k)
  have hfin : (fun k : Fin cfg.f => if k.val < jf then T.certificate k else U.certificate k) =
      U.certificate := funext fun k => mix_one (certificate k)
  unfold mixAt
  rw [base,mask,mix_one helpers,mix_one total,hsem,mix_one answers,mix_one inactive,
    mix_one first,mix_one folded,mix_one second,mix_one final,hfin]

theorem sem_causal {n : ℕ} (a b : ℕ → Bytes) (r s : Fin n → F) (u v : F) (deg : ℕ)
    (k : Fin n) (init : u = v) (rows : ∀ j : Fin n, j ≤ k → a j.val = b j.val)
    (coins : ∀ j < k, r j = s j) :
    semPolys a r u deg k = semPolys b s v deg k := by
  cases deg with
  | zero => rfl
  | succ deg =>
    rw [semPolys,semPolys]
    apply causal k init _ coins
    intro j hj
    rw [rows j hj]

def SameRoot {X : Type} (a b : GenRoot Bytes X) : Prop := a.pre = b.pre ∧ a.digest = b.digest

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
abbrev Challenge (desc : Description) := Slot (cfgOf desc).n (cfgOf desc).f
local notation "CoinsD" => StarkGen.IOP.Coins c D₀ excluded

theorem fill_base {a b : GenRoots Bytes X₀} (h : SameRoot a.first b.first) :
    (genComplete (leafLayout d reg) a).first = (genComplete (leafLayout d reg) b).first := by
  simp only [genComplete,GenRoot.value,h.1,h.2]

theorem fill_helpers {a b : GenRoots Bytes X₀} (h : SameRoot a.second b.second) :
    (genComplete (leafLayout d reg) a).second = (genComplete (leafLayout d reg) b).second := by
  simp only [genComplete,GenRoot.value,h.1,h.2]

theorem fill_folded {a b : GenRoots Bytes X₀} (h : SameRoot a.folded b.folded) :
    (genComplete (leafLayout d reg) a).folded = (genComplete (leafLayout d reg) b).folded := by
  simp only [genComplete,GenRoot.value,h.1,h.2]

#print axioms mix_fields
#print axioms sem_causal
#print axioms fill_base
#print axioms fill_helpers
#print axioms fill_folded
end StarkGen.FiatShamir.Discharge.Rust
