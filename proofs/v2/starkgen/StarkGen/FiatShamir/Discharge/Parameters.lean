import StarkGen.FiatShamir.Soundness

/-!
# Model parameters of the general non-interactive theorem

`registered_non_interactive` quantifies over an enumeration `e`, a packing
`decode`, a book, a Merkle layout and a scan order. Each of these types is
inhabited for every registered description. The theorem holds for every
choice, so inhabitation only shows that the hypotheses can be instantiated;
it says nothing about which choice matches the Rust verifier.

`registered_uncovered` is `gen_missing` with the schedule condition
discharged by `all_reads`: for every registered description, every
adversary and every book, the probability that the byte trace has no clean
grouped lift is at most `genFactor d * (Q * genReadLimit (cfgOf d)) + J Q`.
It has no hypothesis about the description beyond `Registered`.
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain StarkGen.FiatShamir
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge

theorem enum_exists : Nonempty (Fin orderF ≃ F) := ⟨(Fintype.equivFin F).symm⟩

/-- A fixed-length injective encoding of a finite type by bit lists. -/
def oneHot {α : Type} [Fintype α] (x : α) : List Bool :=
  List.ofFn fun k : Fin (Fintype.card α) => decide (Fintype.equivFin α x = k)

theorem oneHot_length {α : Type} [Fintype α] (x : α) :
    (oneHot x).length = Fintype.card α := List.length_ofFn

theorem oneHot_injective {α : Type} [Fintype α] : Function.Injective (oneHot (α := α)) := by
  intro x y h
  have h' := congrFun (List.ofFn_injective h) (Fintype.equivFin α x)
  simp only [decide_true] at h'
  exact ((Fintype.equivFin α).injective (of_decide_eq_true h'.symm)).symm

def anyScan (I₂ : Type) [Fintype I₂] : IOP.Scan I₂ where
  order := (univ : Finset (IOP.Line₁ I₂)).toList
  distinct := nodup_toList _
  all := toList_toFinset _

/-- A layout whose leaf decoders return zero. Paths are one-hot codes of
`Line₁ I₂ ⊕ I₂`, so both path families are injective and of equal length. -/
def zeroLayout (cfg : Config) (I₂ : Type) [Fintype I₂] :
    GenLayout cfg I₂ M F G Bytes where
  zero := []
  c1 _ _ _ := (fun _ => 0, 0)
  c2 _ _ _ _ := 0
  fold _ _ := 0
  height := Fintype.card (IOP.Line₁ I₂ ⊕ I₂)
  path i := oneHot (Sum.inl i : IOP.Line₁ I₂ ⊕ I₂)
  pathLen _ := oneHot_length _
  distinct _ _ h := Sum.inl_injective (oneHot_injective h)
  foldedPath i := oneHot (Sum.inr i : IOP.Line₁ I₂ ⊕ I₂)
  foldedLen _ := oneHot_length _
  foldedDistinct _ _ h := Sum.inr_injective (oneHot_injective h)

section Registered

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)

local instance instSampleParam : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

theorem decode_exists (e : Fin orderF ≃ F) :
    Nonempty (GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded)) :=
  genEncodable d hreg e

theorem layout_exists : Nonempty (GenLayout c I M F G Bytes) := ⟨zeroLayout c I⟩

theorem scan_exists : Nonempty (IOP.Scan I) := ⟨anyScan I⟩

/-- The random-oracle accounting for every registered description, with no
schedule hypothesis: `Q` arbitrary adversary reads. -/
theorem registered_uncovered (fmt : SeedFormat) (e : Fin orderF ≃ F)
    (decode : GenPacking (genSchedule d hreg e) (IOP.Game c D₀ excluded))
    (book : Book (IOP.Game c D₀ excluded) Bytes (GenRaw (genSchedule d hreg e)))
    (u : User) (Q : ℕ) :
    prob (event fun y : Words Q =>
      ¬ genCovered d hreg fmt e decode book u Q (byteRun u Q [] y)) ≤
      genFactor d * ((Q : ℚ) * genReadLimit c) + J Q := by
  have h := gen_missing d hreg fmt e decode book u (all_reads hreg fmt u Q 0)
  simpa [genError, genAllowance] using h

end Registered

#print axioms oneHot_injective
#print axioms decode_exists
#print axioms layout_exists
#print axioms scan_exists
#print axioms registered_uncovered

end StarkGen.FiatShamir.Discharge
