import StarkGen.Bytecode.PrefixHonest

/-! The message law computed directly from filled columns and the
honest sumcheck initial value on a common fixed tape. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset V2.ZK
open scoped Classical
variable {M F : Type} [Field M] [Field F] [Algebra M F] {d : Description}

def messages (t : Tape d M F) (ok : t.toMaps.Guard) (pub : Public (cfgOf d) M F)
    (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) (p : Pads d M F)
    (m : Mask (cfgOf d) F) (s : Spare (cfgOf d) F) (u v : Column (cfgOf d) F) : Messages (cfgOf d) M F :=
  let a := fill (ordinary b w) p
  let col := t.maskCol m s
  let obs := t.observe col
  let q := t.toMaps.basis ok (u + mix t.weights.1 a col,v + mix t.weights.2 a col)
  let rounds : RoundsOf (cfgOf d) F :=
    (∑ bits : Fin (cfgOf d).n → Bool, evaluate (boolPt bits) m,
      fun i j => suffix (cfgOf d).n i * m.2 i j + b.offset w p i j)
  render t.x pub (active t.toMaps a,rounds,obs.1,obs.2,(t.observe u,t.observe v),q)

variable [Fintype M] [Fintype F]

/-- Use the same finite function space instance as Zk.real. -/
private def drawMasks (E I J : Type) [Field E] [Fintype E] [Fintype I] [Fintype J] :=
  uniformOfFintype (Masks E I J)

def distribution (t : Tape d M F) (ok : t.toMaps.Guard) (pub : Public (cfgOf d) M F)
    (b : Prover d M F) (w : IOP.Witness (cfgOf d) M) : PMF (Messages (cfgOf d) M F) :=
  (uniformOfFintype (Pads d M F)).bind fun p =>
  (drawMasks F (Fin (cfgOf d).n) (Fin (cfgOf d).dR)).bind fun m =>
  (uniformOfFintype (Spare (cfgOf d) F)).bind fun s =>
  (uniformOfFintype (Column (cfgOf d) F)).bind fun u =>
  (uniformOfFintype (Column (cfgOf d) F)).bind fun v =>
    PMF.pure (messages t ok pub b w p m s u v)

local notation "cfg" => cfgOf d

omit [Fintype M] in
theorem messages_eq (hm : d.masked = true) (hf : Nat.card F = (2^31-1)^5)
    (t : Tape d M F) (ok : t.toMaps.Guard) (pack : Packing d t)
    (pub : Public cfg M F) (b : Prover d M F) (w : IOP.Witness cfg M)
    (p : Pads d M F) (m : Mask cfg F) (s : Spare cfg F) (u v : Column cfg F) :
    messages t ok pub b w p m s u v =
      render t.x pub (t.toMaps.pad p + active t.toMaps (ordinary b w),
        roundMap (2^((cfg).n-1)) (suffix (cfg).n) m + (0,b.offset w p),
        t.toMaps.sparePad.toAddMonoidHom s + t.nonMask m,evaluate t.x m,
        (t.observe.toAddMonoidHom u,t.observe.toAddMonoidHom v),t.toMaps.basis ok (u,v) + t.other ok (ordinary b w) p m s) := by
  let a := fill (ordinary b w) p
  let col := t.maskCol m s
  have eq : t.toMaps.basis ok (u + mix t.weights.1 a col,v + mix t.weights.2 a col) =
      t.toMaps.basis ok (u,v) + t.other ok (ordinary b w) p m s := by
    exact map_add (t.toMaps.basis ok) (u,v) (mix t.weights.1 a col,mix t.weights.2 a col)
  simp only [messages,mask_sum hf,read_fill,observe_mask t hm pack]
  dsimp only [a,col] at eq
  have h : roundMap (2^((cfg).n-1)) (suffix (cfg).n) m + (0,b.offset w p) =
      ((sampleRounds m).1,fun i j => suffix (cfg).n i * m.2 i j + b.offset w p i j) :=
    Prod.ext (add_zero _) rfl
  rw [eq,h]
  rfl

theorem distribution_eq (hm : d.masked = true) (hf : Nat.card F = (2^31-1)^5)
    (t : Tape d M F) (ok : t.toMaps.Guard) (pack : Packing d t)
    (pub : Public cfg M F) (b : Prover d M F) (w : IOP.Witness cfg M) :
    distribution t ok pub b w = view t ok pub b w := by
  simp only [distribution,messages_eq hm hf t ok pack]
  unfold drawMasks view real
  rfl

/-- Equality of the entire algebraic message distribution. The proof
compares each real distribution to a single witness-independent PMF. -/
theorem witness_masking {K I : Type} [Field K]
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
    distribution t ok pub (proverOf d input bit ξ t r build) w =
      distribution t ok pub (proverOf d input bit ξ t r build) w' := by
  rw [distribution_eq hm hf t ok pack,distribution_eq hm hf t ok pack]
  exact fixed_prefix reg scope hm hf input bit ξ D t r ok pack sem pub build bal w w' hw hw'

#print axioms distribution_eq
#print axioms witness_masking

/-
The coefficient-order implementation needs the following bridge before
one can construct Packing from array writes alone. The row index includes
a permutation of base-four digits and a reduction into Row. Prove that
the permutation preserves the range and has an inverse before projecting
spare and selected positions.

theorem coefficient_permutation (reg : Registered d) :
    Function.Bijective (fun j : Fin (2^(cfgOf d).n) =>
      (rowOf (logicalIndex d j.val) : IOP.Row (cfgOf d)))
-/
end StarkGen.Zk.Prefix
