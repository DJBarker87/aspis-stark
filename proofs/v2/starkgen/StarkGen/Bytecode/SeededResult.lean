import StarkGen.Bytecode.SeededAgreement

/-! Compare projected caller histories for the variable configuration.
The table covers every program input and adaptive caller query at every horizon. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
open V2.Sound.RO (reduce)

namespace Variable
open Layouts
variable {d : Description}
local notation "cfg" => cfgOf d

open Future Shared
variable {I K S H : Type} [Field K] [Fintype S] [Fintype H] {a : ℕ}
  (c : Context d I K) (w : H → IOP.Witness (cfgOf d) M)
  (h : Lazy.History Bytes radix a) (caller : H → Caller S H) (q : ℕ)

def system := circuits (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc w h
  (fun j => observer (q := q) c (caller j)) (fun _ => read c.reg)
  (fun j => failed d (caller j)) (fun j => run c (w j)) (layout d)

def ideal := Future.simulator c.reg c.input c.bit c.ξ (fun _ : H => read c.reg)
  (fun j => observer (q := q) c (caller j))

local instance resultEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
local notation "cs" => system c w h caller q
local notation "s" => writesAt c.reg c.hm

def circuitLaw (j : H) (b : Blocks d (R d)) (p : Agreement c (w j) b) :
    Collision.Local (cs j) b (m d) :=
  Future.Format.localLaw _ _ _ _ (cs j).observe (fun _ => rfl)
    (records c (w j) b (caller j) h q j p)

theorem public_campaign
    (valid : ∀ j, IOP.Valid cfg (relOf d c.input c.bit c.ξ c.D (verifierZk d)) (w j))
    (agree : ∀ j b, Agreement c (w j) b)
    (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s).toProgram ∧ (∀ j, covered A (run c (w j))) ∧
      (∀ j y u, (session (cs j) y).ask u ∈ A) ∧
      ∀ Q i, Close ((campaign (transition s cs) Q (⟨a,h⟩,i)).map Prod.snd)
        ((uniformOfFintype (Table A)).bind fun t =>
          ideal c caller q Q (Shared.complete A (Lazy.initial h) t) i)
        (bound d (m d) (m d) a q Q) := by
  obtain ⟨B,first,second,suffix⟩ := Shared.domain s cs
  let A := B ∪ (extra ∪ Finset.univ.image h.prior)
  have inc : B ⊆ A := fun _ hk => Finset.mem_union_left _ hk
  have one : covered A (batch s).toProgram := fun i y k e => inc (first i y k e)
  have two : ∀ j, covered A (run c (w j)) := fun j i y k e => inc (second j i y k e)
  have three : ∀ j y u, (session (cs j) y).ask u ∈ A := fun j y u => inc (suffix j y u)
  refine ⟨A,fun _ hk => Finset.mem_union_right _ (Finset.mem_union_left _ hk),
    fun j => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)),one,two,three,?_⟩
  intro Q i
  have space := fun j => reserved c (w j)
  rw [← persistent_campaign A s cs one two space three]
  exact charged_history (index c.reg c.hm) c.reg c.hm c.input c.bit c.ξ c.D c.sc w valid h
    (fun j => observer (q := q) c (caller j)) (fun _ => read c.reg)
    (fun j => failed d (caller j)) (fun j => run c (w j)) (layout d)
    s A one two space three (fun j b => circuitLaw c w h caller q j b (agree j b)) Q i

#print axioms circuitLaw
#print axioms public_campaign
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
