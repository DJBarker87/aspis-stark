import StarkGen.Bytecode.SeededInstructions

/-! Read private cells and public draws only through the strict prefix.
A label operand identifies a specific earlier physical address. -/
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

open Future.Format
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
  (b : Blocks d (R d))

def startAt (d : Description) := cells d*256 + 3*leaves d

def body (reg : Registered d) (h : Binding) (x : X d) (v : Msg d)
    (payload : Tree → ℕ → Bytes) (c1 c2 : Bool) (i : Fin (m d)) :=
  let l := leaves d
  let j := i.val-startAt d
  let f := 4*l+13+2*mid d
  if i.val < startAt d then off d
  else if ¬c1 then off d
  else if j < 2*l then tree d 0 (payload 0) j
  else if j < 2*l+13 then first d h (j-2*l)
  else if ¬c2 then off d
  else if j < 4*l+13 then tree d 1 (payload 1) (j-(2*l+13))
  else if j < f then stage h x v (j-(4*l+13))
  else if (ood d (blocks x)).isNone then off d
  else if j < f+2*l then tree d 2 (payload 2) (j-f)
  else endStage reg x v (j-(f+2*l))

def physical (j : Fin (n d)) : Fin (m d) :=
  address (mid d) (last d) (cells d) (leaves d)
    ⟨cells d*256+j.val,by
      have := j.isLt
      unfold n size at this
      unfold width
      omega⟩

def prior (i : Fin (m d)) (e : Entry (n d)) :=
  physical (d := d) e.left < i ∧ ∀ j, e.right = some j → physical (d := d) j < i

def before (i : Fin (m d)) (v : Words (m d)) : Words (m d) :=
  fun j => if j < i then v j else 0

def prefixAt (i : Fin (m d)) := (layout d (before (d := d) i ((layout d).symm (b,0)))).1

theorem prefix_eq (i : Fin (m d)) (v : Words (m d)) :
    prefixAt (layout d v).1 i = (layout d (before (d := d) i v)).1 := by
  let u := (layout d).symm ((layout d v).1,0)
  have eq : (layout d u).1 = (layout d v).1 := by simp [u]
  have atSlot (j : Fin (m d)) (h : u j = v j) :
      before (d := d) i u j = before (d := d) i v j := by simp [before,h]
  have base := congrArg Prod.fst eq
  have pub := congrArg Prod.snd eq
  apply Prod.ext
  · funext j t
    exact atSlot _ (congrFun (congrFun base j) t)
  · refine Prod.ext (atSlot _ (congrArg Prod.fst pub)) ?_
    have q := congrArg Prod.snd pub
    refine Prod.ext (atSlot _ (congrArg Prod.fst q)) ?_
    have r := congrArg Prod.snd q
    refine Prod.ext (atSlot _ (congrArg Prod.fst r)) ?_
    have s := congrArg Prod.snd r
    refine Prod.ext (atSlot _ (congrArg Prod.fst s)) ?_
    funext j
    exact atSlot _ (congrFun (congrArg Prod.snd s) j)

def instruction (i : Fin (m d)) :=
  let z := prefixAt b i
  let v := loadInput (d := d) z.1
  let e := body c.reg c.header z.2 (produce c w z.2 v) (leafAt c w z.2 v)
    (early (d := d) z.1) (complete (d := d) z.1) i
  if prior (d := d) i e then e else off d

theorem orderedOperands (i : Fin (m d)) (on : (instruction c w b i).on = true) :
    prior (d := d) i (instruction c w b i) := by
  unfold instruction at *
  dsimp only at *
  split
  · assumption
  next h => rw [ite_eq_right h] at on; contradiction

def run : Lazy.Program Bytes radix (m d) where
  input i v := request (instruction c w (layout d v).1 i) (layout d v).2
  causal i x y h := by
    have same : before (d := d) i x = before (d := d) i y := by
      funext j; unfold before; split
      · exact h j (by assumption)
      · rfl
    have eq : instruction c w (layout d x).1 i = instruction c w (layout d y).1 i := by
      unfold instruction
      rw [prefix_eq,prefix_eq,same]
    rw [← eq,request,request]
    split
    next on =>
      obtain ⟨a,b'⟩ := orderedOperands c w _ _ on
      unfold bytes
      have atLabel (k : Fin (n d)) (hk : physical (d := d) k < i) :
          (layout d x).2 k = (layout d y).2 k := h _ hk
      rw [atLabel _ a]
      cases e : (instruction c w (layout d x).1 i).right with
      | none => rfl
      | some k => simp only [Option.elim,atLabel k (b' _ e)]
    · rfl

theorem issued (i : Fin (m d)) (x : Words (n d)) :
    (run c w).input i ((layout d).symm (b,x)) = request (instruction c w b i) x := by
  simp only [run,Equiv.apply_symm_apply]

theorem reserved : Shared.reserved (writesAt c.reg c.hm) (run c w) := by
  intro i y j e
  by_cases hi : i.val < startAt d
  · have skip : instruction c w (layout d y).1 i = off d := by
      simp [instruction,body,hi]
    simp [run,skip,request,off] at e
  · unfold startAt at hi
    have lo : ¬ i.val < cells d*256 := fun h => hi (lt_of_lt_of_le h (Nat.le_add_right _ _))
    simp only [writesAt,Layouts.writes,Layouts.schedule,dite_eq_right lo,dite_eq_right hi]

#print axioms issued
#print axioms reserved
#print axioms run
#print axioms prefix_eq
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
