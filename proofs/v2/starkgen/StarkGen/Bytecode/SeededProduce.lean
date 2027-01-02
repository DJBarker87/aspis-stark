import StarkGen.Bytecode.SeededPhases

/-! Evaluate messages before checking the publication guard. To evaluate
a committed leaf use its index in place of the first query. -/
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

structure Context (d : Description) (I K : Type) [Field K] where
  reg : Registered d
  sc : Scope d
  hm : d.masked = true
  input : ℕ → F
  bit : ℕ → Bool
  ξ : F
  D : IOP.Geometry (cfgOf d) I M F K
  header : Binding

variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
  (x : X d) (v : Input d)

def make (qs : List ℕ) (query : Fin (cfg).q → ℕ) : Msg d :=
  let a := sampleAt x qs
  let t := tape c.reg a
  let coins := challenges x
  let plan := checkedPlan c.reg c.sc c.hm
  let b := proverOf d c.input c.bit c.ξ t coins (builder c.bit coins c.D plan)
  let z := write (index c.reg c.hm) (ordinary b w) v
  let ms := Arrays.unpack c.reg z.2.1
  let cols := Prefix.fill (ordinary b w) z.1
  let mask := t.maskCol ms.1 ms.2
  let obs := t.observe mask
  let u := z.2.2.1
  let y := z.2.2.2
  let q := rawBatch (d := d) (blocks x) cols mask u y
  let rounds : RoundsOf cfg F :=
    (∑ bits : Fin (cfg).n → Bool, evaluate (boolPt bits) ms.1,
      fun i j => suffix (cfg).n i * ms.1.2 i j + b.offset w z.1 i j)
  Prefix.render t.x (publicData c.reg a (blocks x) query)
    (active t.toMaps cols,rounds,obs.1,obs.2,(t.observe u,t.observe y),q)

def produce : Msg d := make c w x v (scanQueries d (blocks x)).accepted (indices x)

def leafAt (tree : Tree) (i : ℕ) :=
  let u := if tree = 2 then 4*i else i
  leafBytes (make c w x v [u] (fun _ => u)) tree ⟨0,(sizes c.reg).2.2.2.2⟩

def values (u : Private (cells d)) := (consume decodeF (cells d) u []).reverse

def loadInput (u : Private (cells d)) : Input d :=
  let xs := values (d := d) u
  (Clock.load _ ((xs.take (NB d)).map fun t => coordinates (t.getD 0) 0),
   Clock.load _ ((xs.drop (NB d)).map (fun t => t.getD 0)))

def early (u : Private (cells d)) :=
  (collect ((values (d := d) u).take (NB d + 2^(cfg).n))).isSome

def complete (u : Private (cells d)) := (collect (values (d := d) u)).isSome

theorem guarded :
    fields (index c.reg c.hm) c.reg c.input c.bit c.ξ c.D (checkedPlan c.reg c.sc c.hm)
      w (read c.reg x) v =
      if ready x ∧ rankGuard c.reg (sample x) (freeRow d) then some (produce c w x v)
      else none := by
  rw [read]
  by_cases h : ready x
  · simp only [h,ite_true,fields,runs_columns,true_and]
    split
    next pass =>
      simp only [message,messages,produce,make,sample,sampleAt,raw_eq]
    next no => rfl
  · simp only [fields,h,false_and,ite_false]

#print axioms guarded
#print axioms leafAt
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
