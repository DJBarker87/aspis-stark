import StarkGen.FiatShamir.Discharge.Restore
import StarkGen.FiatShamir.Discharge.QueryLoop

/-! Coordinate choices for the fifteen stages at the Rust field decoder.
The constant column coefficient is implicit in IOP.batch. -/

open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Payload (quinticBasis limbs)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def copyPair : (Fin 4 → F) ≃ ((F × F) × F × F) where
  toFun f := ((f 0,f 1),f 2,f 3)
  invFun p := ![p.1.1,p.1.2,p.2.1,p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def extensionPair : (Fin 2 → F) ≃ G :=
  (Equiv.piCongrRight fun _ => quinticBasis).trans limbs.symm

theorem extension_pair (b : Fin 2 → Digest) :
    extensionPair (ordinarySampleF ∘ b) = ordinarySampleG (b 0) (b 1) := by
  apply congrArg limbs.symm
  funext i
  fin_cases i <;> rfl

def pairPosition (n : ℕ) : Fin n × Fin 2 ≃ Fin (2*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

def affinePairs (n : ℕ) : (Fin (2*n) → F) ≃ (Fin n → G) :=
  (Equiv.arrowCongr (pairPosition n).symm (Equiv.refl F)).trans <|
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => extensionPair)

theorem affine_pair (n : ℕ) (b : Fin (2*n) → Digest) (j : Fin n) :
    affinePairs n (ordinarySampleF ∘ b) j =
      ordinarySampleG (b ⟨2*j.val,by omega⟩) (b ⟨2*j.val+1,by omega⟩) := by
  refine (extension_pair (fun k => b (pairPosition n (j,k)))).trans ?_
  congr 2 <;> apply Fin.ext
  · exact zero_add _
  · exact add_comm 1 (2*j.val)

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "Lst" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "S" => genSchedule d reg fieldEnum
local instance : Nonempty (StarkGen.Sample c Lst) := sample_exists d reg

def packing : GenPacking S (StarkGen.IOP.Game c D₀ excluded)
  | .copy => copyPair
  | .theta => Equiv.funUnique (Fin 1) F
  | .equality => Equiv.refl _
  | .mu => Equiv.funUnique (Fin 1) F
  | .eta => Equiv.funUnique (Fin 1) F
  | .masked => Equiv.refl _
  | .ood => Equiv.refl _
  | .affineBatch => affinePairs ((cfgOf d).cols-1)
  | .kappa => Equiv.funUnique (Fin 1) F
  | .fold₀ => extensionPair
  | .fold₁ => extensionPair
  | .queries => Equiv.funUnique (Fin 1) (OrderedSample c Lst)
  | .residual => Equiv.funUnique (Fin 1) F
  | .finalBatch => Equiv.funUnique (Fin 1) F
  | .finalRounds => Equiv.refl _

theorem pack_one {X Y : Type} (draw : X → Option Y) (x : Fin 1 → X) :
    pack draw (Equiv.funUnique (Fin 1) Y) x = draw (x 0) := by
  unfold pack
  split
  · rename_i h
    exact (h 0).choose_spec.symm
  · rename_i h
    cases he : draw (x 0) with
    | none => rfl
    | some y =>
      exact (h (fun i => ⟨y,by rw [Subsingleton.elim i 0,he]⟩)).elim

theorem grouped_query (x : GenRaw S) :
    genGrouped (packing d reg) .queries x =
      chooseOrdered c d.protocol.queryDraws (x .queries (0 : Fin 1)) := by
  dsimp only [genGrouped, packing, genSchedule, genQueryStream]
  exact pack_one (chooseOrdered c (I := Lst) (total := 8*d.protocol.queryBlocks)
    d.protocol.queryDraws) (x .queries)

/-- Every position in the IOP decision, and thus in the recorded
residual and final weights, is the corresponding entry of the byte list. -/
theorem grouped_indices (hash : Hash) (x : GenRaw S) (pad : GenPad d reg fieldEnum)
    (s a last : Digest) (payload : Bytes) (ys : List ℕ)
    (absorb : hash (absorbInput s 34 payload) = some a)
    (supply : Served d hash (fun b => genBundle d reg fieldEnum (x,pad) ⟨.queries,(0 : Fin 1),b⟩)
      d.protocol.queryBlocks 0 a [] 0)
    (ok : queries hash s d 34 payload = some (ys,last))
    (w : StarkGen.IOP.Coins c D₀ excluded)
    (coin : genGrouped (packing d reg) .queries x = some (w .queries)) :
    ys = List.ofFn (fun j => idx (d := depthOf d reg) (StarkGen.IOP.index c D₀ excluded w j)) := by
  obtain ⟨t,ht,hy⟩ := queries_order d reg hash (x .queries (0 : Fin 1))
    (pad .queries (0 : Fin 1)) s a last payload ys absorb supply ok
  rw [grouped_query] at coin
  have eq := Option.some.inj (ht.symm.trans coin)
  subst t
  simp only [line_index] at hy
  exact hy

/-- Each of the three post-query strategies reads precisely these indices
when it extends the prefix of the decision tape. -/
theorem book_indices (w : StarkGen.IOP.Coins c D₀ excluded) (i : Test)
    (hi : Test.queries.ctorIdx < i.ctorIdx) :
    StarkGen.IOP.index c D₀ excluded (StarkGen.IOP.fill c D₀ excluded i
      (before (StarkGen.IOP.Game c D₀ excluded) i w)) =
    StarkGen.IOP.index c D₀ excluded w := by
  funext j
  have eq : StarkGen.IOP.fill c D₀ excluded i (before _ i w) .queries = w .queries := by
    simp only [StarkGen.IOP.fill, before, dite_eq_left hi]
  unfold StarkGen.IOP.index
  rw [eq]

theorem batching_cost (cfg : StarkGen.Config) :
    cfg.rowCost .residual + cfg.rowCost .finalBatch =
      (2 * ((cfg.q-1 : ℕ) : ℚ) + 1) * cfg.a := by
  rw [add_mul,one_mul]
  rfl

#print axioms book_indices
#print axioms batching_cost
#print axioms extension_pair
#print axioms affine_pair
#print axioms packing
#print axioms grouped_query
#print axioms grouped_indices

end StarkGen.FiatShamir.Discharge.Rust
