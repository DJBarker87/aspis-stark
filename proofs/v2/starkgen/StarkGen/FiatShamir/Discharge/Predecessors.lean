import StarkGen.FiatShamir.Discharge.Transcript
import P5.Predecessor

/-!
# Reading absorbed rows from the log before a challenge

The paths below describe requests in reverse transcript order. The verifier
can supply their occurrences anywhere in the completed log. The reader
only receives the current key and the log before the current request.
-/

open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange (Cell Linked previousState ancestors parseChain beforeCall)
open StarkGen.Bytecode

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {d : Description} {fmt : SeedFormat} {X : Type}

theorem digest_append (s : Digest) (p : Bytes) : digest (octets s ++ p) 0 = s := by
  unfold digest
  apply (finFunctionFinEquiv (m := 256) (n := 32)).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  apply Fin.ext
  change (((octets s ++ p)[0 + j.val]?).getD 0).toNat = _
  rw [zero_add, List.getElem?_append_left (by rw [octets_length]; exact j.isLt),
    octets_getElem, Option.getD_some]
  exact Nat.mod_eq_of_lt ((finFunctionFinEquiv (m := 256) (n := 32)).symm s j).isLt

theorem digest_suffix (p : Bytes) (s : Digest) : digest (p ++ octets s) p.length = s := by
  have h : digest (p ++ octets s) p.length = digest (octets s ++ []) 0 := by
    unfold digest
    apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
    funext j
    simp [List.getElem?_append_right]
  exact h.trans (digest_append _ _)

/-- Input to the semantic hash, including the five-byte record header. -/
def semanticInput (s : Digest) (r : ℕ) (record : Bytes) : Bytes :=
  octets s ++ ([0, (160 + r).toUInt8] ++ record)

/-- Initialisation, the two forms of absorption, and state advances.
A squeeze is a read of a sample and does not advance the transcript. -/
inductive Edge (d : Description) : Digest → Bytes → Prop
  | semantic (s r record) (hf : semFramed d (semanticInput s r record) r) :
      Edge d s (semanticInput s r record)
  | opening (s r p) (hr : r < 96) (hm : openShape d r = some p.length) :
      Edge d s (absorbInput s r p)
  | init (s) : Edge d s (openingPrefix d ++ octets s)
  | advance (s) (cs : Bytes) (hc : cs.length ≤ 4) : Edge d s (octets s ++ (2 :: cs))

private theorem step_stage (i : Test × ℕ) (x : Bytes) (s root : Digest)
    (hn : i ≠ (.copy, 0)) :
    previousState (.ask i.1 i.2 x s root) = some s ∧
      s ∈ refs (.ask i.1 i.2 x s root) := by
  obtain ⟨i, j⟩ := i
  constructor
  · cases i <;> cases j <;> first | rfl | exact (hn rfl).elim
  · simp [refs]

theorem edge_prev (reg : Registered d) (scope : Scope d) (fmt : SeedFormat)
    {s : Digest} {x : Bytes} (he : Edge d s x) :
    previousState (parse d fmt x) = some s ∧ s ∈ refs (parse d fmt x) := by
  cases he with
  | semantic r record hf =>
    rw [parse_semFramed reg scope fmt hf, semanticInput, digest_append]
    apply step_stage
    unfold semStage
    dsimp only
    split_ifs <;> simp
  | opening r p hr hm =>
    rw [parse_openFramed reg scope fmt (absorb_openFramed d s r hr p hm), absorb_prev]
    apply step_stage
    unfold openStage
    split
    · simp
    · split <;> simp
  | init =>
    have len : (openingPrefix d).length = d.domains.opening.length + 1 := by
      simp [openingPrefix]
    have hf : isOpening d (openingPrefix d ++ octets s) := by
      refine ⟨?_, List.take_left⟩
      rw [List.length_append, len, octets_length, openingSize]
    rw [parse_opening reg scope fmt hf, ← len, digest_suffix]
    exact step_stage (.copy, 5) _ _ _ (by decide)
  | advance cs hc =>
    have hf : isShort (octets s ++ (2 :: cs)) := by
      unfold isShort
      rw [List.length_append, octets_length, List.length_cons,
        List.getElem?_append_right (le_of_eq (octets_length _)), octets_length]
      exact ⟨by omega, by omega, Or.inr rfl⟩
    rw [parse_short reg scope fmt hf, digest_append]
    exact step_stage (.copy, 6) _ _ _ (by decide)

/-- Each edge has a recorded producer. The last input is the seed.
No ordering of the corresponding oracle calls is required here. -/
inductive ToSeed (d : Description) (fmt : SeedFormat) (l : Log Bytes X) :
    Bytes → List (Cell X) → Prop
  | seed {x} (h : isSeed d fmt x) : ToSeed d fmt l x []
  | step {x y} {a : Answer X} {pre cs} (he : Edge d a.1 x)
      (ha : At l pre (parse d fmt y) a) (tail : ToSeed d fmt l y cs) :
      ToSeed d fmt l x (⟨pre, parse d fmt y, a⟩ :: cs)

variable {l pre : Log Bytes X} {bad : Fault Bytes X} {x : Bytes}
  {cs : List (Cell X)} {a : Answer X}

theorem toSeed_linked (reg : Registered d) (scope : Scope d)
    (path : ToSeed d fmt l x cs) : Linked l (parse d fmt x) cs := by
  induction path with
  | seed h =>
    apply Linked.start
    rw [parse_seed reg scope fmt h]
    rfl
  | step he ha _ ih =>
    have hp := edge_prev reg scope fmt he
    exact .step hp.1 hp.2 ha ih

/-- Every predecessor strictly reduces the available prefix length. -/
theorem linked_length {k : Key Bytes} (ok : Clean bad l) (here : At l pre k a)
    (path : Linked l k cs) : cs.length ≤ pre.length := by
  induction path generalizing pre a with
  | start => exact Nat.zero_le _
  | @step k c cs _ hr hc _ ih =>
    have hi := ih hc
    obtain ⟨newer, eq⟩ := beforeCall ok here hc hr
    rw [eq, List.length_append, List.length_cons, List.length_cons]
    omega

def readBack (prior : Log Bytes X) (k : Key Bytes) : List (Cell X) :=
  ancestors (prior.length + 1) prior k

theorem readBack_eq (reg : Registered d) (scope : Scope d) (ok : Clean bad l)
    (here : At l pre (parse d fmt x) a) (path : ToSeed d fmt l x cs) :
    readBack pre (parse d fmt x) = cs := by
  have hp := toSeed_linked reg scope path
  exact parseChain ok here hp _ (Nat.lt_succ_of_le (linked_length ok here hp))

theorem chain_unique (reg : Registered d) (scope : Scope d) (ok : Clean bad l)
    (here : At l pre (parse d fmt x) a) {other : List (Cell X)}
    (p : ToSeed d fmt l x cs) (q : ToSeed d fmt l x other) : cs = other :=
  (readBack_eq reg scope ok here p).symm.trans (readBack_eq reg scope ok here q)

#print axioms edge_prev
#print axioms toSeed_linked
#print axioms linked_length
#print axioms readBack_eq
#print axioms chain_unique

end StarkGen.FiatShamir.Discharge.Rust
