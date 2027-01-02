import StarkGen.Bytecode.PrefixPlacement

/-! The four pre-C2 calls to SemanticWriter::row in prove_inner, with
independent external digest blocks before testing for rejection. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

abbrev orderF : ℕ := (2^31-1)^5
instance : NeZero orderF := ⟨by unfold orderF; positivity⟩

/-- The four u64 limbs of mask.rs::UNIFORM_F_LIMIT_LE_U64, low first. -/
theorem limit :
    0x00004fffffffdd00 + 2^64 * (0x00001bffffffba00 +
      2^64 * (0xfffffffffffffba0 + 2^64 * 0xffffffffffffffff)) =
      radix - radix % orderF := by decide

abbrev Stream (R : Type) := Digest × Digest × Digest × Digest × R
variable {R H : Type} {d : Description} (decode : Fin orderF ≃ F)

def pre (x : Stream R) : IOP.Challenges F :=
  ((reduce decode x.1, reduce decode x.2.1),
   (reduce decode x.2.2.1, reduce decode x.2.2.2.1))

def splitChi (j : Fin 2) : Stream R ≃ Digest × Digest × Digest × Digest × R where
  toFun x := if j = 0 then (x.2.1,x.1,x.2.2) else
    (x.2.2.2.1,x.2.2.1,x.1,x.2.1,x.2.2.2.2)
  invFun x := if j = 0 then (x.2.1,x.1,x.2.2) else
    (x.2.2.1,x.2.2.2.1,x.2.1,x.1,x.2.2.2.2)
  left_inv x := by split <;> rfl
  right_inv x := by split <;> rfl

variable [Fintype R] [Nonempty R]
    (read : Stream R → Option (Frame d)) (post : Stream R → Outcome d → PMF H)

def publicBlocks : Source.PublicLaw d H (Stream R) where
  law := uniformOfFintype _
  frame x := (read x).map fun s => {s with z := {s.z with copy := pre decode x}}
  coins := pre decode
  post := post

theorem challengeLaw : Source.challengeLaw (publicBlocks decode read post) := by
  constructor
  · intro x s h
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  · apply block_atoms (pre decode) splitChi (fun _ y => reduce decode y.1) decode
    · norm_num [orderF,V2.Sound.base]
    · intro j x
      fin_cases j <;> rfl

#print axioms challengeLaw
#print axioms limit
end StarkGen.Zk.Prefix.Seeded
