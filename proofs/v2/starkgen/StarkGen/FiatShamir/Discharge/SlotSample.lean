import StarkGen.FiatShamir.Discharge.FieldRows

/-! Which digest coordinates supply the coin at each challenge key.
A round reads its own coordinate from the vector at that key. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

def slotValue (x : X₀) (pad : GenPad d reg fieldEnum)
    (w : StarkGen.IOP.Coins c D₀ excluded) (s : Slot (cfgOf d).n (cfgOf d).f) : Prop :=
  let y := genBundle d reg fieldEnum (x,pad)
  match s with
  | .sem j => ordinarySampleF (y ⟨.masked,j,(0 : Fin 1)⟩) = (w .masked : Fin (cfgOf d).n → F) j
  | .fin j => ordinarySampleF (y ⟨.finalRounds,j,(0 : Fin 1)⟩) = (w .finalRounds : Fin (cfgOf d).f → F) j
  | .block i _ _ =>
    match i with
    | .copy => ((ordinarySampleF (y ⟨.copy,(0 : Fin 4),(0 : Fin 1)⟩),ordinarySampleF (y ⟨.copy,(1 : Fin 4),(0 : Fin 1)⟩)),
        ordinarySampleF (y ⟨.copy,(2 : Fin 4),(0 : Fin 1)⟩),ordinarySampleF (y ⟨.copy,(3 : Fin 4),(0 : Fin 1)⟩)) = w .copy
    | .theta => ordinarySampleF (y ⟨.theta,(0 : Fin 1),(0 : Fin 1)⟩) = w .theta
    | .equality => ∀ j : Fin (cfgOf d).n,
        ordinarySampleF (y ⟨.equality,j,(0 : Fin 1)⟩) = (w .equality : Fin (cfgOf d).n → F) j
    | .mu => ordinarySampleF (y ⟨.mu,(0 : Fin 1),(0 : Fin 1)⟩) = w .mu
    | .eta => ordinarySampleF (y ⟨.eta,(0 : Fin 1),(0 : Fin 1)⟩) = w .eta
    | .ood => ∀ j : Fin d.protocol.oodPoints,
        outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts (fun k => y ⟨.ood,j,k⟩) =
          some ((w .ood : Fin (cfgOf d).k → Outside excluded) j)
    | .affineBatch => ∀ j : Fin ((cfgOf d).cols-1),
        ordinarySampleG (y ⟨.affineBatch,⟨2*j.val,by change _ < 2*((cfgOf d).cols-1); omega⟩,(0 : Fin 1)⟩)
          (y ⟨.affineBatch,⟨2*j.val+1,by change _ < 2*((cfgOf d).cols-1); omega⟩,(0 : Fin 1)⟩) =
          (w .affineBatch : Fin ((cfgOf d).cols-1) → G) j
    | .kappa => ordinarySampleF (y ⟨.kappa,(0 : Fin 1),(0 : Fin 1)⟩) = w .kappa
    | .fold₀ => ordinarySampleG (y ⟨.fold₀,(0 : Fin 2),(0 : Fin 1)⟩) (y ⟨.fold₀,(1 : Fin 2),(0 : Fin 1)⟩) = w .fold₀
    | .fold₁ => ordinarySampleG (y ⟨.fold₁,(0 : Fin 2),(0 : Fin 1)⟩) (y ⟨.fold₁,(1 : Fin 2),(0 : Fin 1)⟩) = w .fold₁
    | .queries => chooseOrdered c d.protocol.queryDraws (x .queries (0 : Fin 1)) = some (w .queries)
    | .residual => ordinarySampleF (y ⟨.residual,(0 : Fin 1),(0 : Fin 1)⟩) = w .residual
    | .finalBatch => ordinarySampleF (y ⟨.finalBatch,(0 : Fin 1),(0 : Fin 1)⟩) = w .finalBatch
    | .masked | .finalRounds => False

private theorem unpack_id {X Y : Type} {n : ℕ} (f : X → Option Y) (x : Fin n → X)
    (v : Fin n → Y) : pack f (Equiv.refl _) x = some v ↔ ∀ i, f (x i) = some (v i) := by
  refine ⟨fun h => packed_id f x h,fun h => ?_⟩
  have ok : ∀ i, ∃ y, f (x i) = some y := fun i => ⟨v i,h i⟩
  rw [pack,dite_eq_left ok]
  exact congrArg some (funext fun i => Option.some.inj ((ok i).choose_spec.symm.trans (h i)))

theorem slot_sample (x : X₀) (pad : GenPad d reg fieldEnum)
    (w : StarkGen.IOP.Coins c D₀ excluded) (s : Slot (cfgOf d).n (cfgOf d).f) :
    CoinsAt d reg (genGrouped (packing d reg)) s x w ↔ slotValue d reg x pad w s := by
  cases s with
  | sem j =>
    change (∃ v : Fin (cfgOf d).n → F,
      pack (genFieldStream fieldEnum (cfgOf d).n).draw (Equiv.refl _) (x .masked) = some v ∧
        v j = (w .masked : Fin (cfgOf d).n → F) j) ↔ _
    erw [field_draws]
    constructor
    · rintro ⟨v,e,h⟩
      cases Option.some.inj e
      exact h
    · intro h
      exact ⟨_,rfl,h⟩
  | fin j =>
    change (∃ v : Fin (cfgOf d).f → F,
      pack (genFieldStream fieldEnum (cfgOf d).f).draw (Equiv.refl _) (x .finalRounds) = some v ∧
        v j = (w .finalRounds : Fin (cfgOf d).f → F) j) ↔ _
    erw [field_draws]
    constructor
    · rintro ⟨v,e,h⟩
      cases Option.some.inj e
      exact h
    · intro h
      exact ⟨_,rfl,h⟩
  | block i hm hf =>
    change genGrouped (packing d reg) i x = some (w i) ↔ _
    cases i
    case masked | finalRounds => contradiction
    case queries => rw [grouped_query]; rfl
    case ood =>
      exact unpack_id (outsideDraw excluded ordinarySampleF d.protocol.oodMaxAttempts)
        (x .ood) (w .ood)
    all_goals
      simp only [genGrouped,packing,genSchedule]
      erw [field_draws,Option.some.injEq]
    case equality => exact funext_iff
    case affineBatch =>
      erw [funext_iff]
      exact forall_congr' fun j => by erw [affine_pair]; rfl
    case fold₀ | fold₁ => erw [extension_pair]; rfl
    all_goals rfl

#print axioms slot_sample
end StarkGen.FiatShamir.Discharge.Rust
