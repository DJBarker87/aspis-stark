import StarkGen.Bytecode.PrefixSolve

/-! Local LogUp calculations. The first example pairs two producer
entries in one row with their consumers in two separate rows. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {F : Type} [Field F]

private def twoOne : Table := ⟨2,1,0,0,0,[],[]⟩
private def produce (x : F) :=
  logupFinal twoOne (fun i => if i = 0 then x else 0)
    (fun i => if i < 2 then 1 else 0) 1 1
private def consume (x : F) :=
  logupFinal twoOne (fun i => if i = 2 then x else 0)
    (fun i => if i = 2 then 1 else 0) 1 1

def pairedSum (x : F) := solve (produce x) + solve (consume x) + solve (consume (0:F))

private theorem p (x h : F) : produce x h = (1-x)*((1-x)*h-(1+(1-x))) := by
  simp [produce,logupFinal,twoOne,show Ico 2 3 = {2} from by decide,
    show range 2 = {0,1} from by decide]
  simp [show ({0,1} : Finset ℕ).erase 1 = {0} from by decide]

private theorem c (x h : F) : consume x h = (1-x)*(h*(1-x)+1) := by
  simp [consume,logupFinal,twoOne,show Ico 2 3 = {2} from by decide,
    show range 2 = {0,1} from by decide]

/-- The paired fingerprints are (x,0) on each side and chi is one.
Both instances satisfy all the cleared row equations by solved. -/
theorem paired_pole : pairedSum (0:F) = 0 ∧ pairedSum (1:F) = -1 := by
  simp only [pairedSum,solve,p,c]
  constructor <;> ring_nf

/-- With one producer, one empty consumer and no pole, two different
nonzero chi values require different helpers even at a single row. -/
theorem alias_conflict (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    let tb : Table := ⟨1,1,0,0,0,[],[]⟩
    let f := fun z => logupFinal tb (fun _ => (0:F)) (fun i => if i = 0 then 1 else 0) 1 z
    ¬ ∃ h, f x h = 0 ∧ f y h = 0 := by
  intro tb f
  rintro ⟨h,a,b⟩
  have eq (z : F) (nz : z ≠ 0) (hz : f z h = 0) : h = z⁻¹ := by
    have e := logup_row tb (fun _ => 0) (fun i => if i = 0 then 1 else 0)
      1 z h (by simpa using nz) hz
    simpa [tb,show Ico 1 2 = {1} from by decide] using e
  exact ne (inv_injective ((eq x hx a).symm.trans (eq y hy b)))

#print axioms paired_pole
#print axioms alias_conflict
end StarkGen.Zk.Prefix
