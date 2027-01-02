import StarkGen.Bytecode.SeededWhole

/-! Free base and helper entries in arbitrary row sets. The caller can
use any enumeration of the two arrays. Extension entries consist of D,
free helper cells, U and V. All columns use the same row type. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

set_option synthInstance.maxSize 1024
namespace Layouts
open Arrays
variable {d : Description}
local notation "cfg" => cfgOf d
abbrev BIndex (d : Description) := Bases (cfgOf d) × FreeIndex d
abbrev EIndex (d : Description) := IOP.Row (cfgOf d) ⊕
  (Helpers (cfgOf d) × FreeIndex d) ⊕ IOP.Row (cfgOf d) ⊕ IOP.Row (cfgOf d)
abbrev NB (d : Description) := Fintype.card (BIndex d)
abbrev NE (d : Description) := Fintype.card (EIndex d)

theorem count (reg : Registered d) (hm : d.masked = true) : cells d = NB d + NE d := by
  have h := (reserved reg hm).1
  have e : (cfg).cols-3 = (cfg).base + ((cfg).cols-(cfg).base-3) := by omega
  simp only [cells,NB,NE,EIndex,BIndex,Bases,Helpers,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,row_card reg,e,Nat.add_mul]
  omega

structure Indexing (d : Description) where
  base : BIndex d ≃ Fin (NB d)
  ext : EIndex d ≃ Fin (NE d)

def enumeration (d : Description) : Indexing d := ⟨Fintype.equivFin _,Fintype.equivFin _⟩

abbrev Input (d : Description) := (Fin (NB d) → M) × (Fin (NE d) → F)
abbrev Values (d : Description) :=
  Pads d M F × Col d × Col d × Col d

variable (ix : Indexing d) (a : Ordinary (cfgOf d) M F)

def write (x : Input d) : Values d :=
  ((fun i r => x.1 (ix.base (i,r)) - a.1 i r.val,
    fun i r => x.2 (ix.ext (.inr (.inl (i,r)))) - a.2 i r.val),
    fun r => x.2 (ix.ext (.inl r)),
    fun r => x.2 (ix.ext (.inr (.inr (.inl r)))),
    fun r => x.2 (ix.ext (.inr (.inr (.inr r)))))

def readBack (z : Values d) : Input d :=
  (fun i => let p := ix.base.symm i
            z.1.1 p.1 p.2 + a.1 p.1 p.2.val,
   fun i => match ix.ext.symm i with
     | .inl r => z.2.1 r
     | .inr (.inl p) => z.1.2 p.1 p.2 + a.2 p.1 p.2.val
     | .inr (.inr (.inl r)) => z.2.2.1 r
     | .inr (.inr (.inr r)) => z.2.2.2 r)

def arrays : Input d ≃ Values d where
  toFun := write ix a
  invFun := readBack ix a
  left_inv x := by
    apply Prod.ext
    · funext i
      simp [write,readBack]
    · funext i
      obtain ⟨j,rfl⟩ := ix.ext.surjective i
      rcases j with r|p|r|r <;> simp [write,readBack]
  right_inv z := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals funext i; simp [write,readBack]

theorem overwrite (x : Input d) (i : Bases cfg) (j : Helpers cfg) (r : FreeIndex d) :
    (fill a (write ix a x).1).1 i r.val = x.1 (ix.base (i,r)) ∧
    (fill a (write ix a x).1).2 j r.val = x.2 (ix.ext (.inr (.inl (j,r)))) := by
  simp [fill,write,free,r.property]

private def maskDraw (E I J : Type) [Field E] [Fintype E] [Fintype I] [Fintype J] :=
  uniformOfFintype (Masks E I J)

private theorem same {A : Type} {i j : Fintype A} [Nonempty A] :
    @uniformOfFintype A i _ = @uniformOfFintype A j _ := by
  cases Subsingleton.elim i j
  rfl

variable (reg : Registered d) (hm : d.masked = true)
def message (t : Tape d M F) (pass : t.toMaps.Guard) (pub : Public cfg M F)
    (b : Prover d M F) (w : IOP.Witness cfg M) (x : Input d) :=
  let z := write ix (ordinary b w) x
  let ms := unpack reg z.2.1
  messages t pass pub b w z.1 ms.1 ms.2 z.2.2.1 z.2.2.2

include hm in
theorem distribution_law (t : Tape d M F) (pass : t.toMaps.Guard) (pub : Public cfg M F)
    (b : Prover d M F) (w : IOP.Witness cfg M) :
    ((uniformOfFintype (Input d)).bind fun x => PMF.pure (message ix reg t pass pub b w x)) =
      distribution t pass pub b w := by
  let f (z : Values d) := PMF.pure (messages t pass pub b w z.1 (unpack reg z.2.1).1
    (unpack reg z.2.1).2 z.2.2.1 z.2.2.2)
  refine (bind_uniform_equiv (arrays ix (ordinary b w)) f).trans ?_
  rw [← uniform_prod_bind f]
  unfold distribution
  apply congrArg (PMF.bind _)
  funext p
  rw [← uniform_prod_bind (fun y : Col d × Col d × Col d => f (p,y))]
  let g (ms : Mask cfg F × Spare cfg F) :=
    (uniformOfFintype (Col d × Col d)).bind fun uv =>
      PMF.pure (messages t pass pub b w p ms.1 ms.2 uv.1 uv.2)
  simp only [f,← splitD_apply reg hm]
  refine (bind_uniform_equiv (splitD reg hm) g).trans ?_
  rw [← uniform_prod_bind g]
  have eq : uniformOfFintype (Mask cfg F) =
      maskDraw F (Fin (cfg).n) (Fin (cfg).dR) := by unfold maskDraw; exact same
  rw [eq]
  apply congrArg (PMF.bind _)
  funext m
  apply congrArg (PMF.bind _)
  funext z
  exact (uniform_prod_bind (fun uv : Col d × Col d =>
    PMF.pure (messages t pass pub b w p m z uv.1 uv.2))).symm

#print axioms count
#print axioms arrays
#print axioms overwrite
#print axioms distribution_law
end Layouts
end StarkGen.Zk.Prefix.Seeded
