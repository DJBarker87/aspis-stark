import StarkGen.Bytecode.PrefixBatch
import StarkGen.Zk.FixedTape
import StarkGen.Bytecode.PrefixSlices

/-! Algebraic messages on a fixed passing tape. The public header,
challenge rows and query geometry are fixed by the statement and tape. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {c : Config} {M F : Type} [Field M] [Field F] [Algebra M F]

/-- A G element in the public quadratic basis. -/
abbrev Quad (F : Type) := F × F

structure FoldData (c : Config) (F : Type) where
  polys : Fin 2 → Fin 6 → Quad F
  opened : Fin c.q → Fin 4 → Quad F
  finalVector : Fin (2^c.n/16) → Quad F
  certificate : Fin (c.n-4) → Fin 2 → Quad F

structure Messages (c : Config) (M F : Type) [Field F] where
  initial : F
  -- Each round sends its constant and coefficients of degrees 2 through d.
  rounds : Fin c.n → F × (Fin (c.dR-1) → F)
  ordinary : Readings c M F
  maskDirect : Direct c F
  maskClaim : F
  hidingColumns : Obs c F × Obs c F
  boundary : Quad F
  folds : FoldData c F
  inverses : Fin c.q → Fin 5 → M

/-- The first nOpen point slots are semantic openings, followed by OOD.
Only the fibre components are transformed to wire order. -/
structure Public (c : Config) (M F : Type) where
  baseFibre : Fibres c M → Fibres c M
  extFibre : Fibres c F → Fibres c F
  fold : Column c F × Column c F → FoldData c F
  inverses : Fin c.q → Fin 5 → M

def encodeObs {L : Type} (f : Fibres c L → Fibres c L)
    (o : (Points c F × Fibres c L) × F) := ((o.1.1,f o.1.2),o.2)

def running (x : Fin c.n → F) (r : RoundsOf c F) : ℕ → F
  | 0 => r.1
  | k+1 => if h : k < c.n then running x r k / 2 +
      changeAt (x ⟨k,h⟩) (r.2 ⟨k,h⟩) else 0

def wireRounds (x : Fin c.n → F) (r : RoundsOf c F) (i : Fin c.n) :
    F × (Fin (c.dR-1) → F) :=
  ((running x r i.val - ∑ j, r.2 i j)/2,fun j => r.2 i ⟨j.val+1,by omega⟩)

def render (x : Fin c.n → F) (pub : Public c M F)
    (v : View (Readings c M F) (RoundsOf c F) (Direct c F) F (Obs c F)
      (Column c F × Column c F)) : Messages c M F :=
  let (a,r,y,z,uv,q) := v
  { initial := r.1
    rounds := wireRounds x r
    ordinary := (fun i => encodeObs pub.baseFibre (a.1 i),fun i => encodeObs pub.extFibre (a.2 i))
    maskDirect := (y.1,pub.extFibre y.2)
    maskClaim := z
    hidingColumns := (encodeObs pub.extFibre uv.1,encodeObs pub.extFibre uv.2)
    boundary := (0,0)
    folds := pub.fold q
    inverses := pub.inverses }

/-- The ordinary helper trace has a fixed offset for a fixed witness.
The positive coefficients and intermediate partial sums may inspect
all ordinary padding. -/
structure Prover (d : Description) (M F : Type) where
  helpers : IOP.Witness (cfgOf d) M → Helpers (cfgOf d) → Column (cfgOf d) F
  offset : IOP.Witness (cfgOf d) M → Pads d M F → Positive F (cfgOf d).n (cfgOf d).dR

def ordinary (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) : Ordinary (cfgOf d) M F := (w,b.helpers w)

def HonestProver (t : Tape d M F) (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) : Prop :=
  ∀ p, ∃ u, Honest t.x (b.offset w p)
    (t.eta * t.constraint (active t.toMaps (fill (ordinary b w) p))) u

variable [Fintype M] [Fintype F]

def view (t : Tape d M F) (ok : t.toMaps.Guard) (pub : Public (cfgOf d) M F)
    (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) : PMF (Messages (cfgOf d) M F) :=
  real t.toMaps.pad (active t.toMaps (ordinary b w)) (2^((cfgOf d).n-1)) (suffix (cfgOf d).n)
    (b.offset w) t.toMaps.sparePad.toAddMonoidHom t.nonMask (evaluate t.x)
    t.observe.toAddMonoidHom (t.toMaps.basis ok) (t.other ok (ordinary b w)) (render t.x pub)

local notation "cfg" => cfgOf d

theorem simulated (reg : Registered d) (hm : d.masked = true)
    (hf : Nat.card F = (2^31-1)^5) (t : Tape d M F) (ok : t.toMaps.Guard)
    (pack : Packing d t) (pub : Public cfg M F) (b : Prover d M F)
    (w : IOP.Witness cfg M) (hw : HonestProver t b w) :
    view t ok pub b w = simulate t.observe.toAddMonoidHom (t.toMaps.basis ok)
      t.terminal t.aggregate (render t.x pub) := by
  have two : (2:F) ≠ 0 := by simpa using natCast_ne_zero hf 2 (by decide) (by decide)
  have hn : 1 ≤ (cfg).n := le_trans (by decide : 1 ≤ 4) (dim reg.1)
  refine fixedTape _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t.toMaps.padding_onto ok)
    (LinearMap.range_eq_top.mp ok.spareRank) ⟨0,hn⟩ (pow_ne_zero _ two)
    (fun i => pow_ne_zero _ two) two ?_ (batch t hm pack ok (ordinary b w))
  intro p m
  obtain ⟨u,h⟩ := hw p
  rw [read_fill] at h
  exact endClaim _ _ _ two hn _ h m

/-- Reserved columns U,V,D are zero in the ordinary summand. The ZK
opening and additive masks are handled separately. -/
def trace (a : Ordinary c M F) : IOP.Trace c F := fun j =>
  if h : j.val < c.base then liftBase (a.1 ⟨j.val,h⟩) else
  if g : j.val - c.base < c.cols-c.base-3 then a.2 ⟨_,g⟩ else 0

def constraintAt (d : Description) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (t : Tape d M F) (z : IOP.Challenges F) (θ : F) (ζ : Fin (cfgOf d).n → F)
    (μ : F) (a : Ordinary (cfgOf d) M F) (x : Fin (cfgOf d).n → F) : F :=
  t.eta * result d (Bytecode.atPoint input bit ξ (trace a) z θ ζ μ t.eta x)

def CorrectRounds (d : Description) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (t : Tape d M F) (z : IOP.Challenges F) (θ : F) (ζ : Fin (cfgOf d).n → F)
    (μ : F) (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) : Prop :=
  ∀ p, let a := fill (ordinary b w) p
       Slices (constraintAt d input bit ξ t z θ ζ μ a) t.x (b.offset w p)
         (t.eta * t.constraint (active t.toMaps a))

/-- Satisfying witnesses use the same public statement, fixed tape and
renderer. The honest sumcheck equations are required for each satisfying
trace separately, including after arbitrary ordinary padding. -/
theorem prefix_private {K I : Type} [Field K]
    (reg : Registered d) (hm : d.masked = true) (hf : Nat.card F = (2^31-1)^5)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (t : Tape d M F) (ok : t.toMaps.Guard) (pack : Packing d t)
    (pub : Public cfg M F) (b : Prover d M F)
    (z : IOP.Challenges F) (θ : F) (ζ : Fin (cfg).n → F) (μ : F)
    (honest : ∀ w, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w →
      CorrectRounds d input bit ξ t z θ ζ μ b w)
    (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w') :
    view t ok pub b w = view t ok pub b w' := by
  have two : (2:F) ≠ 0 := by simpa using natCast_ne_zero hf 2 (by decide) (by decide)
  have sim (v : IOP.Witness cfg M) (hv : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) v) :=
    simulated reg hm hf t ok pack pub b v (fun p => ⟨_,honest_levels two (honest v hv p)⟩)
  exact (sim w hw).trans (sim w' hw').symm

#print axioms simulated
#print axioms prefix_private
end StarkGen.Zk.Prefix
