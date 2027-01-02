import StarkGen.Bytecode.PrefixColumns
import StarkGen.Bytecode.PrefixSampler

/-! One external tape per proof. In the ideal commitment experiment
node labels and leaf salts are fresh independent words. Shared nodes,
including repeated folded queries, read the same word. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode V2.ZK
open V2.Sound (M F)
open scoped Classical V2.Sound.Concrete

abbrev Word := Fin (2^256)
abbrev Tree := Fin 3

/-- commit.rs::commit_folded appends salted zero leaves up to the full
fibre count. Only the queried indices are divided by four. -/
def depth (d : Description) (_b : Tree) :=
  d.shape.n + d.protocol.logBlowup - 2

abbrev Forest (d : Description) :=
  (b : Tree) → Fin (depth d b + 2) → Fin (2^depth d b) → Word

variable {d : Description}
local notation "cfg" => cfgOf d

structure Frame (d : Description) where
  a : Draw (cfgOf d) M F
  z : Coins (cfgOf d) F
  pub : Public (cfgOf d) M F
  query : Fin (cfgOf d).q → ℕ

structure ProofView (d : Description) where
  fields : Messages (cfgOf d) M F
  roots : Tree → Word
  salts : Tree → Fin (cfgOf d).q → Word
  paths : (b : Tree) → Fin (cfgOf d).q → Fin (depth d b) → Word
  positions : Fin (cfgOf d).q → ℕ

def leaf (s : Frame d) (b : Tree) (i : Fin (cfg).q) :=
  if b = 2 then s.query i / 4 else s.query i

/-- Level zero stores salts. Node levels start at one. -/
def disclose (s : Frame d) (m : Messages cfg M F) (h : Forest d) : ProofView d where
  fields := m
  roots b := h b ⟨depth d b + 1,by omega⟩ ⟨0,by positivity⟩
  salts b i := h b 0 (Fin.ofNat _ (leaf s b i))
  paths b i l := h b ⟨l.val+1,by omega⟩
    (Fin.ofNat _ ((leaf s b i / 2^l.val) ^^^ 1))
  positions := s.query

theorem same_fold (s : Frame d) (m : Messages cfg M F) (h : Forest d)
    (i j : Fin (cfg).q) (e : s.query i / 4 = s.query j / 4) :
    (disclose s m h).salts 2 i = (disclose s m h).salts 2 j ∧
      (disclose s m h).paths 2 i = (disclose s m h).paths 2 j := by
  simp [disclose,leaf,e]

inductive Outcome (d : Description) where
  | rejected
  | published (proof : ProofView d)

def publish (s : Frame d) (m : Messages cfg M F) : PMF (Outcome d) :=
  (uniformOfFintype (Forest d)).map fun h => .published (disclose s m h)

variable (reg : Registered d) (input : ℕ → F) (bit : ℕ → Bool) (ξ : F)

/-- none encodes public sampler rejection. The guard is checked once. -/
def ideal : Option (Frame d) → PMF (Outcome d)
  | none => PMF.pure .rejected
  | some s =>
    if h : columnGuard reg s.a then
      (simulator reg input bit ξ s.a s.z
        ((guard_iff reg s.a).mp ((columns_iff reg s.a).mp h)) s.pub).bind (publish s)
    else PMF.pure .rejected

variable {I K : Type} [Field K] (D : IOP.Geometry (cfgOf d) I M F K)
  (plan : Plan d) (w : IOP.Witness (cfgOf d) M)

def external : Option (Frame d) → PMF (Outcome d)
  | none => PMF.pure .rejected
  | some s =>
    if h : columnGuard reg s.a then
      (distribution (tape reg s.a) ((guard_iff reg s.a).mp ((columns_iff reg s.a).mp h))
        s.pub (proverOf d input bit ξ (tape reg s.a) s.z (builder bit s.z D plan)) w).bind
          (publish s)
    else PMF.pure .rejected

def good : Option (Frame d) → Prop
  | none => True
  | some s => safeAt bit s.z D plan w

theorem ideal_eq (sc : Scope d) (hm : d.masked = true)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (s : Option (Frame d)) (hs : good bit D plan w s) :
    external reg input bit ξ D plan w s = ideal reg input bit ξ s := by
  cases s with
  | none => rfl
  | some s =>
    simp only [external,ideal]
    split
    · rw [registered_simulation reg input bit ξ s.a s.z D sc hm _ s.pub plan w hw hs]
    · rfl

/-- The public continuation can include the frame, earlier history and
further randomised observations. Any behaviour on a pole costs at most
its unconditional probability, even if the prover stops before the guard. -/
theorem ideal_bound {Ω V : Type} [Fintype Ω] (sc : Scope d) (hm : d.masked = true)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (law : PMF Ω) (frame : Ω → Option (Frame d)) (post : Ω → Outcome d → PMF V)
    (pole : Ω → PMF V) :
    Close (law.bind fun x =>
        if good bit D plan w (frame x) then
          (external reg input bit ξ D plan w (frame x)).bind (post x)
        else pole x)
      (law.bind fun x => (ideal reg input bit ξ (frame x)).bind (post x))
      (avg law fun x => if good bit D plan w (frame x) then 0 else 1) := by
  apply mixture
  intro x
  split
  · rename_i h
    rw [ideal_eq reg input bit ξ D plan w sc hm hw _ h]
    exact Close.same _
  · exact Close.one _ _

#print axioms same_fold
#print axioms ideal_eq
#print axioms ideal_bound
end StarkGen.Zk.Prefix
