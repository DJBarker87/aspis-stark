import StarkGen.Bytecode.SeededPublication

/-! A request occupies eight positions on a fixed oracle. After publication the remaining positions ignore their results. A caller receives one outcome per request. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Requests
open Future Shared
variable {H S I K : Type} [Field K] {a : ℕ}

abbrev State (H : Type) := H × Fin 8 × Bool

def restart : Except Control.Error Bytes → Except Control.Error Bytes
  | .error .slot => .error .guard
  | z => z

def next (j : State H) (h : H) (done : Bool) : State H :=
  if j.2.1 = 7 then (h,0,false) else (h,j.2.1+1,done)

def dispatch (r : H → Caller S H) (j : State H) : Caller (Option S) (State H) where
  start z := if j.2.2 then none else
    match restart z with
    | .error .guard => if j.2.1 = 7 then some ((r j.1).start (.error .guard)) else none
    | z => some ((r j.1).start z)
  ask s := match s with
    | none => []
    | some t => (r j.1).ask t
  update s y := s.map (fun t => (r j.1).update t y)
  finish s := match s with
    | none => PMF.pure (next j j.1 j.2.2)
    | some t => ((r j.1).finish t).map (fun h => next j h true)
  abort := PMF.pure (next j j.1 j.2.2)

theorem guard (r : H → Caller S H) (h : H) (i : Fin 8) (hi : i ≠ 7) :
    (dispatch r (h,i,false)).start (.error .guard) = none ∧
    (dispatch r (h,i,false)).finish none = PMF.pure (h,i+1,false) := by
  simp [dispatch,restart,hi,next]

theorem stopped (r : H → Caller S H) (h : H) (i : Fin 8) (z) :
    (dispatch r (h,i,true)).start z = none := rfl

theorem eighth (r : H → Caller S H) (h : H) (z) :
    (dispatch r (h,7,false)).start z = some ((r h).start (restart z)) := by
  cases z with
  | ok _ => rfl
  | error err => cases err <;> rfl

variable (c : Context d I K) (h : Lazy.History Bytes radix a) (r : H → Caller S H) (q : ℕ)
local instance commonEq : DecidableEq Bytes := fun a b => Classical.propDecidable (a = b)
local notation "W" => H → IOP.Witness (cfgOf d) M
local notation "s₀" => writesAt c.reg c.hm

def realSystem (w : W) := system c (fun j : State H => w j.1) h (dispatch r) q

variable [Fintype H] [Fintype S]

theorem common (extra : Finset Bytes) :
    ∃ A : Finset Bytes, extra ⊆ A ∧ (∀ j, h.prior j ∈ A) ∧
      covered A (batch s₀).toProgram ∧
      ∀ w : W, (∀ j, covered A (run c (w j))) ∧
        ∀ j y u, (session (realSystem c h r q w j) y).ask u ∈ A := by
  have dom (w : W) := Shared.domain s₀ (realSystem c h r q w)
  choose D batchOk ops asks using dom
  let U := Finset.univ.biUnion D
  let A := U ∪ (extra ∪ Finset.univ.image h.prior)
  have inc (w : W) {b} (e : b ∈ D w) : b ∈ A :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,e⟩)
  refine ⟨A,fun _ e => Finset.mem_union_right _ (Finset.mem_union_left _ e),
    fun j => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)),
    fun i v k e => inc 0 (batchOk 0 i v k e),fun w => ⟨?_,?_⟩⟩
  · exact fun j i v k e => inc w (ops w (j,0,false) i v k e)
  · exact fun j y u => inc w (asks w j y u)

#print axioms common
#print axioms eighth
end Requests

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
