import StarkGen.FiatShamir.Discharge.Extract
import StarkGen.Bytecode.DeclaredLayout

/-! The two seed formats and the mask matrices of masking.rs at
d13ac37aa2b. Work with the decoded suffix of an accepted declaration.
Expand the grouped boundary sum and the two halves of each pair. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def unboundInput (d : Description) (pub : List Bytes) (root : Bytes) :=
  d.domains.seed.map Nat.toUInt8 ++ [0] ++ le32 pub.flatten.length ++ pub.flatten ++ root

def startFor (d : Description) (fmt : SeedFormat) (pub : List Bytes)
    (root : Bytes) (hash : Hash) : Option Digest :=
  match fmt with
  | .bound id => seed d id pub root hash
  | .unbound => do
    guard (pub.length ≤ 12 ∧ d.seedLen ≤ 160)
    hash (unboundInput d pub root)

theorem unbound_frame (d : Description) (root : Digest) (pub : List Bytes)
    (hp : pub.flatten.length = publicBytes d) :
    isSeed d .unbound (unboundInput d pub (octets root)) := by
  unfold unboundInput
  rw [hp]
  constructor
  · simp only [List.length_append, List.length_map, List.length_singleton, octets_length,
      le32_length, hp, seedLenOf, unboundSeedSize, Description.seedLen]
    omega
  · change ((seedPrefix d .unbound ++ pub.flatten ++ octets root).take
      (seedPrefix d .unbound).length) = _
    rw [List.append_assoc, List.take_left]

def maskPosition (d : Description) (suffix : Option Declared.Layout) (i l : ℕ) : ℕ :=
  let w := d.protocol.sumcheckDegree + 1
  match suffix with
  | none => 2^d.shape.n - d.shape.n*w + i*w + l
  | some a => Declared.index a.positions w i l

def maskMatrix (d : Description) (suffix : Option Declared.Layout) (alpha eq : List F)
    (kappa : F) (u v : Fin 4) : F :=
  let boundary := match suffix with
    | none => 0
    | some a => ∑ b ∈ Finset.range eq.length,
        if Declared.boundaryBit a (16*b+4*v.val+u.val) then eq.getD b 0 else 0
  boundary + ∑ i ∈ Finset.range d.shape.n, ∑ l ∈ Finset.range (d.protocol.sumcheckDegree+1),
    let j := maskPosition d suffix i l
    if j%4 = u.val ∧ (j/4)%4 = v.val then
      kappa^(1+d.shape.nOpen) * (alpha.getD i 0)^l * eq.getD (j/16) 0
    else 0

def withMask (suffix : Option Declared.Layout) : TableWeight :=
  fun pw d alpha fold kappa r eq digits =>
    let matrix := maskMatrix d suffix alpha eq kappa
    let part := ∑ v : Fin 4, fold.2^perm v *
      ∑ u : Fin 4, fold.1^perm u * toG (matrix u v)
    atTableG pw d alpha fold kappa r eq digits + part / 16

theorem pair_power {K : Type} [Field K] (w s : ℕ) (x k a b : K) :
    (x^w*b+a)*k*x^s = k*x^s*a + k*x^(s+w)*b := by
  rw [pow_add]
  ring

theorem mask_position (d : Description) (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
    maskIndex d i l = rowOf (logicalIndex d (maskPosition d none i.val l.val)) := rfl

theorem declared_position {d : Description} (reg : Registered d) (a : Declared.Layout)
    (i : Fin (cfgOf d).n) (l : Fin ((cfgOf d).dR+1)) :
    (Declared.placement reg a).position i l =
      rowOf (logicalIndex d (maskPosition d (some a) i.val l.val)) := rfl

theorem declared_boundary {d : Description} (reg : Registered d) (a : Declared.Layout)
    (r : StarkGen.IOP.Row (cfgOf d)) :
    (Declared.placement reg a).boundary (logicalRows reg r) =
      Declared.boundaryBit a (rowIdx r) :=
  Declared.boundary_at reg a ⟨rowIdx r,row_lt (dim reg.1) r⟩

variable (d : Description) (reg : Registered d)

def tableFor (suffix : Option Declared.Layout) : TableWeight :=
  if d.masked || suffix.isSome then withMask suffix else atTableG

def weightsFor : Option Declared.Layout → ZkWeights (cfgOf d) F G
  | none => verifierZk d
  | some a => declaredZk (Declared.placement reg a)

def modeReport (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (pub : List Bytes) (proof : Bytes) (t : Trace) :=
  verifyWith d (startFor d fmt pub) (tableFor d suffix) magic pub proof (fun x => t.lookup x)

def modeFailure (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (magic : Bytes) (t : Trace) : Prop :=
  d.protocol.zk = true ∧ ∃ pub proof r,
    modeReport d fmt suffix magic pub proof t = some r ∧
    ¬ ∃ v, recover d reg fmt (weightsFor d reg suffix) pub t r = some v ∧
      StarkGen.IOP.Valid (cfgOf d) (publicRelation d reg (weightsFor d reg suffix) pub) v

theorem ordinary_iff (off : d.masked = false) (id : Digest) (magic : Bytes) (t : Trace) :
    Failure d reg id magic t ↔ modeFailure d reg (.bound id) none magic t := by
  have he (pub proof) : modeReport d (.bound id) none magic pub proof t =
      verifyReport d id magic pub proof (fun x => t.lookup x) := by
    unfold modeReport tableFor
    rw [off]
    rfl
  constructor
  · rintro ⟨pub,proof,h,miss⟩
    obtain ⟨r,hr⟩ := accepts_report h
    refine ⟨h.2.1,pub,proof,r,(he pub proof).trans hr,?_⟩
    unfold byteExtract at miss
    rw [hr] at miss
    exact miss
  · rintro ⟨zk,pub,proof,r,hr,miss⟩
    rw [he] at hr
    refine ⟨pub,proof,⟨off,zk,?_⟩,?_⟩
    · unfold verifyInner
      rw [hr]
      rfl
    · unfold byteExtract
      rw [hr]
      exact miss

#print axioms unbound_frame
#print axioms pair_power
#print axioms mask_position
#print axioms declared_position
#print axioms declared_boundary
#print axioms ordinary_iff
end StarkGen.FiatShamir.Discharge.Rust
