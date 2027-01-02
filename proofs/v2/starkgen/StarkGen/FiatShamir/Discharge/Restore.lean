import StarkGen.FiatShamir.Discharge.Prover

/-!
# Restoration for decoded submission rules

`GenRestoration` (Restoration.lean) asks, for every submission accepted by a
rule on a log, for a prover whose run is the Merkle-completed transcript and
whose accounting strategy `strategyOf` is what the book returned at every
logged challenge of that submission.

A decoded rule designates, for each challenge slot of a submission (the
thirteen block stages, the `n` masked rounds and the `f` final rounds), the
log entry of that challenge, and requires that a fixed decoder `dec`, applied
to the log before that entry and the entry's key only, returns a
representative submission with the same public input, the same fields absorbed
before that challenge (`mixAt`), and the same coins before it. The book of
the rule runs the decoder and returns the strategy value of the constant
prover of the representative (`bookDec`).

`decoded_restoration` proves `GenRestoration` for every decoded rule, every
decoder and every masking family `zk`: the prover is `constProver` of the
completed transcript (`run_const`), and the book value equals the strategy
value by the locality lemmas of `Prover.lean`. No property of the decoder is
assumed; what a decoder has to satisfy for an actual verifier run appears in
`transfer`, where an accepted byte trace must produce a submission of the rule.

Statement class: model theorem (deterministic).
-/

open Finset
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded excluded_size)
open StarkGen StarkGen.IOP StarkGen.Bytecode StarkGen.Domain StarkGen.FiatShamir
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge

/-- The challenge slots of one verifier run: block stages, masked rounds, final rounds. -/
inductive Slot (n f : ℕ) where
  | block (i : Test) (hm : i ≠ .masked) (hf : i ≠ .finalRounds)
  | sem (j : Fin n)
  | fin (j : Fin f)

namespace Slot
variable {n f : ℕ}

def stage : Slot n f → Test
  | block i _ _ => i
  | sem _ => .masked
  | fin _ => .finalRounds

def num : Slot n f → ℕ
  | block .. => 0
  | sem j => j.val
  | fin j => j.val

end Slot

/-- A designated challenge entry: the log before it, and its key fields and answer. -/
structure Pos (P X : Type) where
  pre : Log P X
  payload : P
  prev : Digest
  root : Digest
  ans : Answer X

def Slot.key {n f : ℕ} {P X : Type} (s : Slot n f) (p : Pos P X) : Key P :=
  .ask s.stage s.num p.payload p.prev p.root

/-- The slot named by a challenge key. -/
def slotOf (n f : ℕ) {P : Type} : Key P → Option (Slot n f)
  | .ask i k _ _ _ =>
    if hm : i = .masked then (if h : k < n then some (.sem ⟨k, h⟩) else none)
    else if hf : i = .finalRounds then (if h : k < f then some (.fin ⟨k, h⟩) else none)
    else if k = 0 then some (.block i hm hf) else none
  | _ => none

theorem slotOf_key {n f : ℕ} {P X : Type} (s : Slot n f) (p : Pos P X) :
    slotOf n f (s.key p) = some s := by
  cases s with
  | block i hm hf => simp [Slot.key, Slot.stage, Slot.num, slotOf, hm, hf]
  | sem j => simp [Slot.key, Slot.stage, Slot.num, slotOf, j.isLt]
  | fin j => simp [Slot.key, Slot.stage, Slot.num, slotOf, j.isLt]

/-- A transcript with zero fields (used only for keys that name no slot). -/
def zeroMessages (cfg : Config) (I₂ B E K : Type) [Field B] [Field E] [Field K] :
    Messages cfg I₂ B E K where
  base := 0
  mask := 0
  helpers := 0
  total := 0
  semantic _ := ⟨0, by simp⟩
  answers := 0
  inactive := 0
  first := ⟨0, by simp⟩
  V := 0
  second := ⟨0, by simp⟩
  final := 0
  certificate _ := ⟨0, by simp⟩

section Registered

variable (d : Description) (hreg : Registered d)

local notation "c" => cfgOf d
local notation "I" => Last (depthOf d hreg)
local notation "D₀" => geometry (cfgOf d) (depthOf d hreg)
local notation "S" => Game (cfgOf d) (geometry (cfgOf d) (depthOf d hreg)) excluded

local instance instSampleRestore : Nonempty (StarkGen.Sample c I) := sample_exists d hreg

variable {P X : Type}

/-- The Merkle-completed transcript of a submission. -/
def full (layout : GenLayout c I M F G P) (u : GenSubmission d hreg P X) : Messages c I M F G :=
  genFill layout u.messages (genComplete layout u.roots)

/-- The accounting strategy of the constant prover of a transcript, for public input
`(pub, bit, ξ)`. -/
def stratOf (zk : ZkWeights c F G) (pub : ℕ → F) (bit : ℕ → Bool) (ξ : F) (T : Messages c I M F G) : Strategy S :=
  strategyOf c D₀ (coefficientAir (logicalRows hreg) (airOf d pub bit ξ D₀ zk)) excluded ((rowBits (dim hreg.1)).symm.trans (logicalRows hreg).symm)
    (fun t => layoutOf d bit (logicalTrace (logicalRows hreg) t)) (firstDirection (Config.ok128_sound hreg.2.2).1) (constProver c D₀ excluded T)

/-- Replace the stage-`.masked` message. -/
def atMasked (x : (S .masked).message) (v : ∀ i, (S i).message) : ∀ i, (S i).message
  | .masked => x
  | .copy => v .copy
  | .theta => v .theta
  | .equality => v .equality
  | .mu => v .mu
  | .eta => v .eta
  | .ood => v .ood
  | .affineBatch => v .affineBatch
  | .kappa => v .kappa
  | .fold₀ => v .fold₀
  | .fold₁ => v .fold₁
  | .queries => v .queries
  | .residual => v .residual
  | .finalBatch => v .finalBatch
  | .finalRounds => v .finalRounds

/-- Replace the stage-`.finalRounds` message. -/
def atFinal (x : (S .finalRounds).message) (v : ∀ i, (S i).message) : ∀ i, (S i).message
  | .finalRounds => x
  | .copy => v .copy
  | .theta => v .theta
  | .equality => v .equality
  | .mu => v .mu
  | .eta => v .eta
  | .masked => v .masked
  | .ood => v .ood
  | .affineBatch => v .affineBatch
  | .kappa => v .kappa
  | .fold₀ => v .fold₀
  | .fold₁ => v .fold₁
  | .queries => v .queries
  | .residual => v .residual
  | .finalBatch => v .finalBatch

/-- The book value at a slot, computed from a representative submission `v`. For a
sub-round the earlier round challenges are those of `v`, not the padding of the
current oracle answer. -/
def valueAt (zk : ZkWeights c F G) (layout : GenLayout c I M F G P) (s : Slot (cfgOf d).n (cfgOf d).f) (v : GenSubmission d hreg P X) : ∀ i, (S i).message :=
  let st := stratOf d hreg zk v.pub v.bit v.ξ (full d hreg layout v)
  let base : ∀ i, (S i).message := fun i => play S st i v.w
  match s with
  | .block .. => base
  | .sem j =>
    let R : Rounds F (cfgOf d).n (cfgOf d).L (cfgOf d).dR := st .masked (before S .masked v.w)
    atMasked d hreg (⟨fun i _ => R.sent i (prefixAt j (v.w .masked)),
      fun i k _ => R.truth i k (prefixAt j (v.w .masked))⟩ : Rounds F (cfgOf d).n (cfgOf d).L (cfgOf d).dR) base
  | .fin j =>
    let Q : Sequence F G (cfgOf d).f 1 2 := st .finalRounds (before S .finalRounds v.w)
    atFinal d hreg ((fun i _ => Q i (prefixAt j (v.w .finalRounds))) :
      Sequence F G (cfgOf d).f 1 2) base

/-- Agreement of a submission `u` with a representative `v` at a slot: the same
public input, the same fields absorbed before the challenge, the same coins before it. -/
def AgreeAt (layout : GenLayout c I M F G P) (s : Slot (cfgOf d).n (cfgOf d).f) (u v : GenSubmission d hreg P X) : Prop :=
  match s with
  | .block i _ _ =>
    mixAt c i.ctorIdx (semBefore c i.ctorIdx) 0 (full d hreg layout u) (full d hreg layout v) =
      full d hreg layout v ∧ CoinsBefore c i u.w v.w
  | .sem j =>
    mixAt c 5 (j.val + 1) 0 (full d hreg layout u) (full d hreg layout v) = full d hreg layout v ∧
      CoinsBefore c .masked u.w v.w ∧
      ∀ k : Fin (cfgOf d).n, k < j → (u.w .masked : Fin (cfgOf d).n → F) k = (v.w .masked : Fin (cfgOf d).n → F) k
  | .fin j =>
    mixAt c 14 (cfgOf d).n (j.val + 1) (full d hreg layout u) (full d hreg layout v) =
      full d hreg layout v ∧ CoinsBefore c .finalRounds u.w v.w ∧
      ∀ k : Fin (cfgOf d).f, k < j →
        (u.w .finalRounds : Fin (cfgOf d).f → F) k = (v.w .finalRounds : Fin (cfgOf d).f → F) k

def Agree (layout : GenLayout c I M F G P) (s : Slot (cfgOf d).n (cfgOf d).f) (u v : GenSubmission d hreg P X) : Prop :=
  u.pub = v.pub ∧ u.bit = v.bit ∧ u.ξ = v.ξ ∧ AgreeAt d hreg layout s u v


/-- The coins a designated entry supplies to the submission. -/
def CoinsAt (sample : Sampler S X) (s : Slot (cfgOf d).n (cfgOf d).f) (x : X) (w : Coins c D₀ excluded) : Prop :=
  match s with
  | .block i _ _ => sample i x = some (w i)
  | .sem j => ∃ y : Fin (cfgOf d).n → F, sample .masked x = some y ∧
      y j = (w .masked : Fin (cfgOf d).n → F) j
  | .fin j => ∃ y : Fin (cfgOf d).f → F, sample .finalRounds x = some y ∧
      y j = (w .finalRounds : Fin (cfgOf d).f → F) j


/-- A decoded rule: every slot of the submission has a designated log entry whose
answer supplies the slot's coins, and the decoder, reading the log before the
entry and its key, returns a representative that agrees with the submission. -/
def DecodedR (layout : GenLayout c I M F G P) (sample : Sampler S X) (dec : Slot (cfgOf d).n (cfgOf d).f → Log P X → Key P → Option (GenSubmission d hreg P X)) (l : Log P X) (u : GenSubmission d hreg P X) (pos : Slot (cfgOf d).n (cfgOf d).f → Pos P X) :
    Prop :=
  ∀ s, At l (pos s).pre (s.key (pos s)) (pos s).ans ∧
    CoinsAt d hreg sample s (pos s).ans.2 u.w ∧
    ∃ v, dec s (pos s).pre (s.key (pos s)) = some v ∧ Agree d hreg layout s u v

def decodedSubmit (layout : GenLayout c I M F G P) (sample : Sampler S X) (dec : Slot (cfgOf d).n (cfgOf d).f → Log P X → Key P → Option (GenSubmission d hreg P X)) (l : Log P X) (u : GenSubmission d hreg P X) : Prop :=
  ∃ pos, DecodedR d hreg layout sample dec l u pos

/-- The book of the decoder: for a key naming a slot, the strategy value of the
representative the decoder reads from the log before the key. -/
def bookDec (zk : ZkWeights c F G) (layout : GenLayout c I M F G P) (dec : Slot (cfgOf d).n (cfgOf d).f → Log P X → Key P → Option (GenSubmission d hreg P X)) : Book S P X := fun pre k =>
  match slotOf (cfgOf d).n (cfgOf d).f k with
  | some s =>
    match dec s pre k with
    | some v => valueAt d hreg zk layout s v
    | none => fun i => stratOf d hreg zk (pub := 0) (bit := fun _ => false) (ξ := 0) (T := zeroMessages c I M F G) i
        (fun _ => Classical.arbitrary _)
  | none => fun i => stratOf d hreg zk (pub := 0) (bit := fun _ => false) (ξ := 0) (T := zeroMessages c I M F G) i
      (fun _ => Classical.arbitrary _)

theorem bookDec_eq (zk : ZkWeights c F G) (layout : GenLayout c I M F G P) (dec : Slot (cfgOf d).n (cfgOf d).f → Log P X → Key P → Option (GenSubmission d hreg P X)) {s : Slot (cfgOf d).n (cfgOf d).f} {pre : Log P X} {p : Pos P X}
    {v : GenSubmission d hreg P X} (h : dec s pre (s.key p) = some v) :
    bookDec d hreg zk layout dec pre (s.key p) = valueAt d hreg zk layout s v := by
  simp only [bookDec, slotOf_key, h]

attribute [-instance] Fintype.decidablePiFintype in
/-- **Restoration for every decoded rule.** -/
theorem decoded_restoration (zk : ZkWeights c F G) (layout : GenLayout c I M F G P) (sample : Sampler S X) (dec : Slot (cfgOf d).n (cfgOf d).f → Log P X → Key P → Option (GenSubmission d hreg P X)) :
    GenRestoration d hreg zk layout (decodedSubmit d hreg layout sample dec) sample
      (bookDec d hreg zk layout dec) := by
  refine ⟨fun l u hs _ _ => ?_⟩
  obtain ⟨pos, hR⟩ := hs
  refine ⟨constProver c D₀ excluded (full d hreg layout u),
    (run_const c D₀ excluded _ u.w).symm, ⟨?_, ?_, ?_⟩⟩
  · -- block stages
    intro i hm hf
    obtain ⟨hat, hcoin, v, hdec, hp, hb, hx, hmix, hcb⟩ := hR (.block i hm hf)
    refine ⟨_, _, _, _, _, hat, hcoin, ?_⟩
    rw [show Key.ask i 0 (pos (.block i hm hf)).payload (pos (.block i hm hf)).prev
        (pos (.block i hm hf)).root = (Slot.block i hm hf).key (pos (.block i hm hf)) from rfl,
      bookDec_eq d hreg zk layout dec hdec]
    change play S (stratOf d hreg zk v.pub v.bit v.ξ (full d hreg layout v)) i v.w =
      play S (stratOf d hreg zk u.pub u.bit u.ξ (full d hreg layout u)) i u.w
    have loc := block_local c D₀ (coefficientAir (logicalRows hreg) (airOf d u.pub u.bit u.ξ D₀ zk)) excluded
      ((rowBits (dim hreg.1)).symm.trans (logicalRows hreg).symm) (fun t => layoutOf d u.bit (logicalTrace (logicalRows hreg) t)) (firstDirection (Config.ok128_sound hreg.2.2).1)
      (full d hreg layout u) (full d hreg layout v) i hm hf
    rw [hmix] at loc
    unfold play stratOf
    rw [← hp, ← hb, ← hx, loc, before_eq c D₀ excluded hcb]
  · -- masked rounds
    intro j
    obtain ⟨hat, ⟨y, hy, hyj⟩, v, hdec, hp, hb, hx, hmix, hcb, hpre⟩ := hR (.sem j)
    refine ⟨_, y, ⟨_, _, _, _, _, hat, hy, rfl⟩, hyj, ?_, ?_⟩
    · rw [show Key.ask .masked j.val (pos (.sem j)).payload (pos (.sem j)).prev
          (pos (.sem j)).root = (Slot.sem j).key (pos (.sem j)) from rfl,
        bookDec_eq d hreg zk layout dec hdec]
      change (full d hreg layout v).semantic j = (full d hreg layout u).semantic j
      rw [← hmix, mix_semantic c _ _ _ _ _ j (Nat.lt_succ_self _)]
    · intro k
      rw [show Key.ask .masked j.val (pos (.sem j)).payload (pos (.sem j)).prev
          (pos (.sem j)).root = (Slot.sem j).key (pos (.sem j)) from rfl,
        bookDec_eq d hreg zk layout dec hdec]
      have loc := masked_truth c D₀ (coefficientAir (logicalRows hreg) (airOf d u.pub u.bit u.ξ D₀ zk)) excluded
        ((rowBits (dim hreg.1)).symm.trans (logicalRows hreg).symm) (fun t => layoutOf d u.bit (logicalTrace (logicalRows hreg) t))
        (firstDirection (Config.ok128_sound hreg.2.2).1)
        (full d hreg layout u) (full d hreg layout v) (j.val + 1)
        (before S .masked u.w)
      rw [hmix] at loc
      change ((stratOf d hreg zk v.pub v.bit v.ξ (full d hreg layout v) .masked
          (before S .masked v.w) : Rounds F (cfgOf d).n (cfgOf d).L (cfgOf d).dR)).truth j k
          (prefixAt j (v.w .masked : Fin (cfgOf d).n → F)) =
        ((stratOf d hreg zk u.pub u.bit u.ξ (full d hreg layout u) .masked
          (before S .masked u.w) : Rounds F (cfgOf d).n (cfgOf d).L (cfgOf d).dR)).truth j k
          (prefixAt j (u.w .masked : Fin (cfgOf d).n → F))
      unfold stratOf
      rw [← hp, ← hb, ← hx, loc, before_eq c D₀ excluded hcb,
        prefixAt_congr j (fun i hi => (hpre i hi).symm)]
  · -- final rounds
    intro j
    obtain ⟨hat, ⟨y, hy, hyj⟩, v, hdec, hp, hb, hx, hmix, hcb, hpre⟩ := hR (.fin j)
    refine ⟨_, y, ⟨_, _, _, _, _, hat, hy, rfl⟩, hyj, ?_⟩
    rw [show Key.ask .finalRounds j.val (pos (.fin j)).payload (pos (.fin j)).prev
        (pos (.fin j)).root = (Slot.fin j).key (pos (.fin j)) from rfl,
      bookDec_eq d hreg zk layout dec hdec]
    have loc := final_local c D₀ (coefficientAir (logicalRows hreg) (airOf d u.pub u.bit u.ξ D₀ zk)) excluded
      ((rowBits (dim hreg.1)).symm.trans (logicalRows hreg).symm) (fun t => layoutOf d u.bit (logicalTrace (logicalRows hreg) t))
      (firstDirection (Config.ok128_sound hreg.2.2).1)
      (full d hreg layout u) (full d hreg layout v) (before S .finalRounds u.w) j
      (prefixAt j (u.w .finalRounds : Fin (cfgOf d).f → F))
    rw [hmix] at loc
    change ((stratOf d hreg zk v.pub v.bit v.ξ (full d hreg layout v) .finalRounds
        (before S .finalRounds v.w) : Sequence F G (cfgOf d).f 1 2)) j
        (prefixAt j (v.w .finalRounds : Fin (cfgOf d).f → F)) =
      ((stratOf d hreg zk u.pub u.bit u.ξ (full d hreg layout u) .finalRounds
        (before S .finalRounds u.w) : Sequence F G (cfgOf d).f 1 2)) j
        (prefixAt j (u.w .finalRounds : Fin (cfgOf d).f → F))
    unfold stratOf
    rw [← hp, ← hb, ← hx, loc, before_eq c D₀ excluded hcb,
      prefixAt_congr j (fun i hi => (hpre i hi).symm)]

end Registered

#print axioms slotOf_key
#print axioms bookDec_eq
#print axioms decoded_restoration

end StarkGen.FiatShamir.Discharge
