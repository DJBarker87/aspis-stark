import StarkGen.Bytecode.PrefixInterpolation

/-! The public terminal uses only the semantic openings of ordinary
columns. Compute it by re-running the bytecode on those observations. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {M F : Type} [Field M] [Field F] [Algebra M F] {d : Description} {c : Config}

def readCol (a : Readings c M F) (j : IOP.Col c) : Obs c F :=
  if h : j.val < c.base then liftObs (a.1 ⟨j.val,h⟩) else
  if g : j.val - c.base < c.cols-c.base-3 then a.2 ⟨_,g⟩ else 0

theorem read_trace (t : Maps d M F) (a : Ordinary (cfgOf d) M F) (j : IOP.Col (cfgOf d)) :
    readCol (active t a) j = t.observe (trace a j) := by
  simp only [readCol,active,trace]
  split
  · exact (t.compatible _).symm
  · split <;> simp

local notation "cfg" => cfgOf d

theorem points_fit (reg : Registered d) (i : ℕ) (hi : i < d.shape.nOpen) :
    i < (cfg).openings-1+(cfg).k := by
  change i < d.shape.nOpen + (if d.protocol.zk then 1 else 0) - 1 + d.protocol.oodPoints
  rw [(indices reg.2.1).2.2]; simp only [ite_true]; omega

def Semantic (d : Description) (reg : Registered d) (t : Tape d M F) : Prop :=
  ∀ a i (hi : i < d.shape.nOpen),
    (t.observe a).1.1 ⟨i,points_fit reg i hi⟩ =
      ∑ r, a r * openW (d.openingAt i) t.x r

def claims (d : Description) (reg : Registered d) (a : Readings (cfgOf d) M F)
    (o j : ℕ) : F :=
  if h : o < d.shape.nOpen then
    if g : j < (cfgOf d).cols then (readCol a ⟨j,g⟩).1.1 ⟨o,points_fit reg o h⟩ else 0
  else 0

theorem claims_eq (reg : Registered d) (t : Tape d M F) (sem : Semantic d reg t)
    (a : Ordinary cfg M F) :
    claims d reg (active t.toMaps a) = claimsOf d (trace a) t.x := by
  funext o j
  simp only [claims,claimsOf,claimAt]
  split_ifs <;> first | rfl | (rw [read_trace]; exact sem _ _ (by assumption))

def equation (d : Description) (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool)
    (ξ : F) (t : Tape d M F) (r : Coins (cfgOf d) F) (a : Readings (cfgOf d) M F) :=
  result d (termEnv input bit ξ (cfgOf d).n
    (chOf (cfgOf d).n r.copy r.theta r.zeta r.mu t.eta) t.x (claims d reg a))

theorem endpoint (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool)
    (ξ : F) (t : Tape d M F) (r : Coins cfg F) (sem : Semantic d reg t)
    (a : Ordinary cfg M F) :
    constraintAt d input bit ξ t r.copy r.theta r.zeta r.mu a t.x =
      t.eta * equation d reg input bit ξ t r (active t.toMaps a) := by
  rw [equation,claims_eq reg t sem]; rfl

/-- Successful ordinary helper construction and a zero gated Boolean
sum for each padding, as required by the algebraic experiment. -/
def Balanced (d : Description) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)
    (t : Tape d M F) (r : Coins (cfgOf d) F)
    (build : IOP.Witness (cfgOf d) M → Helpers (cfgOf d) → Column (cfgOf d) F)
    (w : IOP.Witness (cfgOf d) M) : Prop :=
  ∀ p, (∑ b : Fin (cfgOf d).n → Bool, constraintAt d input bit ξ t r.copy r.theta r.zeta r.mu
    (fill (w, build w) p) (boolPt b)) = 0

/-- All satisfying witnesses of one statement use the same passing tape.
The offset polynomials come from registration and scope. -/
theorem fixed_prefix [Fintype M] [Fintype F] {K I : Type} [Field K]
    (reg : Registered d) (scope : Scope d) (hm : d.masked = true)
    (hf : Nat.card F = (2^31-1)^5)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (t : Tape d M F) (r : Coins cfg F) (ok : t.toMaps.Guard)
    (pack : Packing d t) (sem : Semantic d reg t) (pub : Public cfg M F)
    (build : IOP.Witness cfg M → Helpers cfg → Column cfg F)
    (bal : ∀ w, IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w →
      Balanced d input bit ξ t r build w)
    (w w' : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (hw' : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w') :
    view t ok pub (proverOf d input bit ξ t r build) w =
      view t ok pub (proverOf d input bit ξ t r build) w' := by
  let u := { t with constraint := equation d reg input bit ξ t r }
  have pack' : Packing d u := ⟨pack.zero,pack.constant,pack.positive,pack.last⟩
  refine prefix_private reg hm hf input bit ξ D u ok pack' pub
    (proverOf d input bit ξ t r build) r.copy r.theta r.zeta r.mu ?_ w w' hw hw'
  intro v hv p
  exact ⟨bal v hv p,interpolate input bit ξ t r reg scope build v p,
    endpoint reg input bit ξ t r sem (fill (v,build v) p)⟩

#print axioms endpoint
#print axioms fixed_prefix
end StarkGen.Zk.Prefix
