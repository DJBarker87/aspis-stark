import StarkGen.FiatShamir.Discharge.Outside

/-! Hash inputs and field coordinates at the scalar, extension and
affine rows. The affine pair at index j has column tag j+1. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {hash : Hash} {s last : Digest} {row : ℕ} {p : Bytes}

theorem scalar_row {t : F} (ok : scalarF hash s row p = some (t,last)) :
    ∃ a b, hash (absorbInput s row p) = some a ∧ hash (octets a ++ [1]) = some b ∧
      hash (octets a ++ [2]) = some last ∧ t = ordinarySampleF b := by
  unfold scalarF at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,ha,b,hb,u,hu,e⟩ := ok
  cases Option.some.inj e
  exact ⟨a,b,ha,hb,hu,rfl⟩

theorem extension_row {t : G} (ok : scalarG hash s row p = some (t,last)) :
    ∃ a lo hi, hash (absorbInput s row p) = some a ∧ hash (octets a ++ [1,0]) = some lo ∧
      hash (octets a ++ [1,1]) = some hi ∧ hash (octets a ++ [2]) = some last ∧
      t = ordinarySampleG lo hi := by
  unfold scalarG at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨a,ha,lo,hlo,hi,hhi,u,hu,e⟩ := ok
  cases Option.some.inj e
  exact ⟨a,lo,hi,ha,hlo,hhi,hu,rfl⟩

theorem affine_row {g : List G} {n : ℕ} (pos : 0 < n)
    (ok : sampleAffineG hash s row p n = some (g,last)) :
    g.length = n ∧ g.getD 0 0 = 1 ∧
    ∃ a, hash (absorbInput s row p) = some a ∧ hash (octets a ++ [2]) = some last ∧
      ∀ j : Fin (n-1), ∃ lo hi,
        hash (octets a ++ [1,(j.val+1).toUInt8,0]) = some lo ∧
        hash (octets a ++ [1,(j.val+1).toUInt8,1]) = some hi ∧
        g.getD (j.val+1) 0 = ordinarySampleG lo hi := by
  unfold sampleAffineG at ok
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tail,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next,hn,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  obtain ⟨len,reads⟩ := successful_map ht
  rw [List.length_range] at len
  refine ⟨by rw [List.length_cons,len]; omega,rfl,a,ha,hn,?_⟩
  intro j
  obtain ⟨x,hx,get⟩ := reads j.val (by rw [List.length_range]; exact j.isLt)
  rw [List.getElem_range] at hx
  obtain ⟨lo,hlo,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨hi,hhi,e⟩ := Option.bind_eq_some_iff.mp hx
  cases Option.some.inj e
  exact ⟨lo,hi,hlo,hhi,by simp [List.getD,get]⟩

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c (Last (depthOf d reg))) := sample_exists d reg

theorem grouped_affine (x : GenRaw (genSchedule d reg fieldEnum)) (g : List G)
    (w : StarkGen.IOP.Coins c D₀ excluded)
    (coin : genGrouped (packing d reg) .affineBatch x = some (w .affineBatch))
    (pos : 0 < (cfgOf d).cols)
    (ok : sampleAffineG hash s 30 p (cfgOf d).cols = some (g,last))
    {a : Digest} (absorb : hash (absorbInput s 30 p) = some a)
    (served : ∀ (j : Fin ((cfgOf d).cols-1)) (k : Fin 2) b,
      hash (octets a ++ [1,(j.val+1).toUInt8,k.val.toUInt8]) = some b →
        b = x .affineBatch (pairPosition ((cfgOf d).cols-1) (j,k))) :
    g.length = (cfgOf d).cols ∧
    w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0) := by
  obtain ⟨len,_,a',ha,_,reads⟩ := affine_row pos ok
  rw [Option.some.inj (ha.symm.trans absorb)] at reads
  refine ⟨len,?_⟩
  let n := (cfgOf d).cols-1
  let b : Fin (2*n) → Digest := x .affineBatch
  have eq : affinePairs n (ordinarySampleF ∘ b) = w .affineBatch :=
    Option.some.inj ((field_draws (affinePairs n) b).symm.trans coin)
  refine eq.symm.trans ?_
  funext j
  obtain ⟨lo,hi,hlo,hhi,hg⟩ := reads j
  rw [hg,served j 0 lo hlo,served j 1 hi hhi]
  exact extension_pair (fun k => b (pairPosition n (j,k)))

#print axioms scalar_row
#print axioms extension_row
#print axioms affine_row
#print axioms grouped_affine
end StarkGen.FiatShamir.Discharge.Rust
