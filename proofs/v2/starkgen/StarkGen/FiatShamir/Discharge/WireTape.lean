import StarkGen.FiatShamir.Discharge.SeedRoute
import StarkGen.FiatShamir.Discharge.Endpoint
import StarkGen.FiatShamir.Discharge.ExecutionRows

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def wireCoins (sample : ℕ → F) (t : Fin d.protocol.oodPoints → Outside excluded)
    (g : List G) (κ : F) (α β : G) (q : OrderedSample c I) (ρ lam : F)
    (rs : Fin (d.shape.n-4) → F) : StarkGen.IOP.Coins c D₀ excluded
  | .copy => ((sample 0,sample 1),sample 2,sample 3)
  | .theta => sample 4
  | .equality => fun i : Fin d.shape.n => sample (5+i.val)
  | .mu => sample (d.shape.n+5)
  | .eta => sample (d.shape.n+6)
  | .masked => fun i : Fin d.shape.n => sample (d.shape.n+7+i.val)
  | .ood => t
  | .affineBatch => fun i : Fin ((cfgOf d).cols-1) => g.getD (i.val+1) 0
  | .kappa => κ
  | .fold₀ => α
  | .fold₁ => β
  | .queries => q
  | .residual => ρ
  | .finalBatch => lam
  | .finalRounds => rs

def wirePayload (seed : Bytes) (body : ℕ → Bytes) (claims ood boundary round₀ round₁
    final batch cert : Bytes) : Test → ℕ → Bytes
  | .copy, _ => seed
  | .theta, _ => body 4
  | .equality, _ => body 5
  | .mu, _ => body (d.shape.n+5)
  | .eta, _ => body (d.shape.n+6)
  | .masked, i => body (d.shape.n+7+i)
  | .ood, _ => claims
  | .affineBatch, _ => ood
  | .kappa, _ => boundary
  | .fold₀, _ => round₀
  | .fold₁, _ => round₁
  | .queries, _ => final
  | .residual, _ => []
  | .finalBatch, _ => batch
  | .finalRounds, i => slice cert (80*i) 80

theorem wire_order (sample : ℕ → F) (t : Fin d.protocol.oodPoints → Outside excluded)
    (g : List G) (κ : F) (α β : G) (q : OrderedSample c I) (ρ lam : F)
    (rs : Fin (d.shape.n-4) → F) (qs : List ℕ)
    (h : qs = List.ofFn (fun j => (lineCardEquiv d reg (StarkGen.IOP.order c q j).val).val)) :
    let w := wireCoins d reg sample t g κ α β q ρ lam rs
    qs = List.ofFn (fun j => idx (d := depthOf d reg) (StarkGen.IOP.index c D₀ excluded w j)) := by
  simp only [line_index] at h
  exact h

#print axioms wireCoins
#print axioms wirePayload
#print axioms wire_order
end StarkGen.FiatShamir.Discharge.Rust
