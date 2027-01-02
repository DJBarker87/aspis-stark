import StarkGen.Bytecode.SeededPacking

/-! Message law on the row-major arrays of prefix.rs, including the
terminal guard result. The distribution of an entire session follows
from an equality for each fixed pair of arrays and public tape. -/
noncomputable section
set_option synthInstance.maxSize 512
namespace StarkGen.Zk.Prefix.Seeded.Arrays
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (radix)
open scoped Classical V2.Sound.Concrete

variable {d : Description} (reg : Registered d) (hm : d.masked = true)
local notation "cfg" => cfgOf d
variable (size : (cfgOf d).n = 10) (layout : intervals d = [(0,512)])
    (next : reserveNext d = true) (cols : (cfgOf d).cols = (cfgOf d).base+3)
    (w : IOP.Witness (cfgOf d) M)

abbrev Base (d : Description) := Fin ((cfgOf d).base*511) → M
abbrev Extension := Fin 3072 → F

include reg hm in
theorem ext_law {H : Type} (k : Mask cfg F → Spare cfg F → Col d → Col d → PMF H) :
    ((uniformOfFintype Extension).bind fun v =>
      let t := triple size v
      let z := unpack reg t.1
      k z.1 z.2 t.2.1 t.2.2) =
    ((uniformOfFintype (Mask cfg F)).bind fun m =>
      (uniformOfFintype (Spare cfg F)).bind fun s =>
      (uniformOfFintype (Col d)).bind fun u =>
      (uniformOfFintype (Col d)).bind fun v => k m s u v) := by
  let f (t : Col d × Col d × Col d) :=
    k (unpack reg t.1).1 (unpack reg t.1).2 t.2.1 t.2.2
  refine (bind_uniform_equiv (Equiv.ofBijective _ (triple_bijective reg size)) f).trans ?_
  rw [← uniform_prod_bind f]
  simp only [f, ← splitD_apply reg hm]
  let g (z : Mask cfg F × Spare cfg F) :=
    (uniformOfFintype (Col d × Col d)).bind fun uv => k z.1 z.2 uv.1 uv.2
  refine (bind_uniform_equiv (splitD reg hm) g).trans ?_
  rw [← uniform_prod_bind g]
  apply congrArg ((uniformOfFintype (Mask cfg F)).bind)
  funext m
  apply congrArg ((uniformOfFintype (Spare cfg F)).bind)
  funext s
  exact (uniform_prod_bind (fun uv : Col d × Col d => k m s uv.1 uv.2)).symm

variable {K I : Type} [Field K] (empty : d.tables.length = 0)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (D : IOP.Geometry (cfgOf d) I M F K)

def outcome (frame : Option (Frame d)) (v : Base d) (e : Extension) : PMF (Outcome d) :=
  match frame with
  | none => PMF.pure .rejected
  | some s =>
    if h : columnGuard reg s.a then
      let t := tape reg s.a
      let ok := (guard_iff reg s.a).mp ((columns_iff reg s.a).mp h)
      let b := proverOf d input bit ξ t s.z (builder bit s.z D (.empty empty))
      let u := triple size e
      let z := unpack reg u.1
      publish s (messages t ok s.pub b w (pads size w v) z.1 z.2 u.2.1 u.2.2)
    else PMF.pure .rejected

private def maskDraw (E I J : Type) [Field E] [Fintype E] [Fintype I] [Fintype J] :=
  uniformOfFintype (Masks E I J)

private theorem uniform_same {A : Type} {i j : Fintype A} [Nonempty A] :
    @uniformOfFintype A i _ = @uniformOfFintype A j _ := by
  cases Subsingleton.elim i j
  rfl

include hm cols layout next in
theorem arrays_law (frame : Option (Frame d)) :
    ((uniformOfFintype (Base d)).bind fun v =>
      (uniformOfFintype Extension).bind (outcome reg size w empty input bit ξ D frame v)) =
      StarkGen.Zk.Prefix.external reg input bit ξ D (.empty empty) w frame := by
  unfold outcome
  cases frame with
  | none => simp [StarkGen.Zk.Prefix.external]
  | some s =>
    by_cases h : columnGuard reg s.a
    · let ok := (guard_iff reg s.a).mp ((columns_iff reg s.a).mp h)
      let b := proverOf d input bit ξ (tape reg s.a) s.z (builder bit s.z D (.empty empty))
      let k := fun p m r u v => publish s (messages (tape reg s.a) ok s.pub b w p m r u v)
      let f := fun p => (uniformOfFintype Extension).bind fun e =>
        let u := triple size e
        let z := unpack reg u.1
        k p z.1 z.2 u.2.1 u.2.2
      simp only [StarkGen.Zk.Prefix.external,dite_eq_left h]
      refine (bind_uniform_equiv (Equiv.ofBijective _
        (pads_bijective size layout next cols w)) f).trans ?_
      simp only [distribution,PMF.bind_bind,PMF.pure_bind]
      apply congrArg ((uniformOfFintype (Pads d M F)).bind)
      funext p
      refine (ext_law reg hm size (k p)).trans ?_
      have same : uniformOfFintype (Mask cfg F) =
          maskDraw F (Fin (cfg).n) (Fin (cfg).dR) := by
        unfold maskDraw
        exact uniform_same
      rw [same]
      rfl
    · simp [StarkGen.Zk.Prefix.external,h]

variable {a l q : ℕ} {H S : Type}
    (h : Lazy.History Bytes radix a) (r : Half d S H (cfgOf d).base l q)
    (read : Stream Rest → Option (Frame d)) (post : Stream Rest → Outcome d → PMF H)

include hm cols layout next in
theorem render_of_arrays
    (each : ∀ x v e, observed h r x (success v) (success e) =
      (outcome reg size w empty input bit ξ D
        ((publicBlocks decodeF read post).frame x) v e).bind (post x)) :
    renders reg empty input bit ξ D w h r read post := by
  intro x
  rw [← arrays_law reg hm size layout next cols w empty input bit ξ D]
  simp only [filled,PMF.bind_bind,each]

#print axioms ext_law
#print axioms arrays_law
#print axioms render_of_arrays
end StarkGen.Zk.Prefix.Seeded.Arrays
