import StarkGen.FiatShamir.Discharge.Encoded

/-! The two values in row 49 are in propagation and query order. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def propagated (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded)
    (g : List G) (values : List F) : G :=
  let claim := batchClaim d g values (a .affineBatch 0) (readG (a .kappa 0) 0) (w .kappa)
  let one := finishRelationRoundG (a .fold₀ 0) (w .fold₀) claim
  finishRelationRoundG ((a .fold₁ 0).drop 32) (w .fold₁) one

theorem second_value (zk : d.protocol.zk = true)
    (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded)
    (g : List G) (hg : g.length = (cfgOf d).cols)
    (coin : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (values : List F) (vals : decodeFSlice (a .ood 0)
      ((d.shape.nOpen+1)*(cfgOf d).cols) = some values) (leaves : GenLeaves I Bytes) :
    propagated d reg a w g values =
      StarkGen.IOP.secondOut c D₀ excluded (genFill (leafLayout d reg) (packet d reg a w) leaves) w := by
  simp only [propagated]
  rw [wire_claim d reg zk a g hg values vals (w .kappa) (readG (a .kappa 0) 0)]
  have e : (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0) =
      StarkGen.IOP.γ c D₀ excluded w := coin.symm
  rw [e]
  rfl

theorem cert_input (zk : d.protocol.zk = true)
    (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded)
    (g : List G) (hg : g.length = (cfgOf d).cols)
    (coin : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (values : List F) (vals : decodeFSlice (a .ood 0)
      ((d.shape.nOpen+1)*(cfgOf d).cols) = some values) (leaves : GenLeaves I Bytes)
    (rhs : G) (query : rhs = StarkGen.IOP.queryClaim c D₀ excluded
      (genFill (leafLayout d reg) (packet d reg a w) leaves) w)
    (row : a .finalBatch 0 = encodeG (propagated d reg a w g values) ++ encodeG rhs) :
    certStart d reg a w =
      StarkGen.IOP.lastClaim c D₀ excluded (genFill (leafLayout d reg) (packet d reg a w) leaves) w := by
  rw [certStart,row,(encoded_pair _ _).1,(encoded_pair _ _).2,
    second_value d reg zk a w g hg coin values vals leaves,query]
  rfl

#print axioms second_value
#print axioms cert_input
end StarkGen.FiatShamir.Discharge.Rust
