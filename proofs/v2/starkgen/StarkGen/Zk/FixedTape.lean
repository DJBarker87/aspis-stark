import StarkGen.Zk.Rounds
import StarkGen.Zk.Batch

/-! Joint algebraic messages for one fixed tape. One instance of the
theorem takes the offsets and column batch of one satisfying witness.
The right hand side has no witness argument. -/
noncomputable section
namespace StarkGen.Zk
open V2.ZK
open scoped Classical
set_option autoImplicit false

/-- A is the joint direct image of the ordinary columns, D the non-mask
image of the mask column, and O the image of one hiding column. -/
abbrev View (A R D F O Q : Type) := A × R × D × F × (O × O) × Q

variable {P A S D F I J X O Q Y : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup S] [AddCommGroup D]
    [AddCommGroup X] [AddCommGroup O] [AddCommGroup Q] [Field F]
    [Fintype I] [Fintype J] [Fintype F]

/-- The renderer can encode rounds, apply the fibre transforms and derive
all fold and certificate messages from the joint view and public tape. -/
def simulate [Fintype A] [Fintype D] [Fintype Q]
    (T : X →+ O) (basis : X × X ≃+ Q) (terminal : A → Rounds F I J → F)
    (aggregate : A → D → F → O × O) (render : View A (Rounds F I J) D F O Q → Y) :
    PMF Y :=
  (uniformOfFintype A).bind fun a =>
  (uniformOfFintype (Rounds F I J)).bind fun r =>
  (uniformOfFintype D).bind fun d =>
  (uniformOfFintype Q).bind fun q =>
    let t := terminal a r
    PMF.pure (render (a, r, d, t, project T basis q - aggregate a d t, q))

/-- The first three draws are ordinary padding, selected mask entries
and spare mask entries. 'other' is the batch before adding U and V.
The round offset includes the public constraint multiplier. -/
def real [Fintype P] [Fintype S] [Fintype X]
    (pad : P →+ A) (active : A) (c : F) (b : I → F) (offset : P → I → J → F)
    (spare : S →+ D) (selected : Masks F I J → D) (mask : Masks F I J → F)
    (T : X →+ O) (basis : X × X ≃+ Q) (other : P → Masks F I J → S → Q)
    (render : View A (Rounds F I J) D F O Q → Y) : PMF Y :=
  (uniformOfFintype P).bind fun p =>
  (uniformOfFintype (Masks F I J)).bind fun m =>
  (uniformOfFintype S).bind fun s =>
  (uniformOfFintype X).bind fun u =>
  (uniformOfFintype X).bind fun v =>
    PMF.pure (render (pad p + active, roundMap c b m + (0, offset p),
      spare s + selected m, mask m, (T u, T v), basis (u,v) + other p m s))

/-- The terminal identity determines the mask claim from the public
rounds and ordinary observations. Compatibility of projection with
batching is a pointwise equality for the other columns. Neither
hypothesis concerns the distribution of the prover's draws. -/
theorem fixedTape [Fintype P] [Fintype A] [Fintype S] [Fintype D] [Fintype X] [Fintype Q]
    (pad : P →+ A) (active : A) (c : F) (b : I → F) (offset : P → I → J → F)
    (spare : S →+ D) (selected : Masks F I J → D) (mask : Masks F I J → F)
    (T : X →+ O) (basis : X × X ≃+ Q) (other : P → Masks F I J → S → Q)
    (terminal : A → Rounds F I J → F) (aggregate : A → D → F → O × O)
    (render : View A (Rounds F I J) D F O Q → Y)
    (paddingRank : Function.Surjective pad) (spareRank : Function.Surjective spare)
    (i₀ : I) (hc : c ≠ 0) (hb : ∀ i, b i ≠ 0) (two : (2 : F) ≠ 0)
    (endClaim : ∀ p m, mask m = terminal (pad p + active) (roundMap c b m + (0, offset p)))
    (batch : ∀ p m s, project T basis (other p m s) =
      aggregate (pad p + active) (spare s + selected m) (mask m)) :
    real pad active c b offset spare selected mask T basis other render =
      simulate T basis terminal aggregate render := by
  unfold real simulate
  rw [← fullRank pad paddingRank active]
  apply congrArg (PMF.bind _)
  funext p
  rw [← roundUniform i₀ hc hb two (offset p)]
  apply congrArg (PMF.bind _)
  funext m
  rw [← fullRank spare spareRank (selected m)]
  apply congrArg (PMF.bind _)
  funext s
  let f := fun uv q => PMF.pure (render (pad p + active, roundMap c b m + (0, offset p),
    spare s + selected m, mask m, uv, q))
  refine (batchUniform T basis (other p m s) f).trans ?_
  rw [batch p m s]
  unfold f
  rw [endClaim p m]

#print axioms fixedTape
end StarkGen.Zk
