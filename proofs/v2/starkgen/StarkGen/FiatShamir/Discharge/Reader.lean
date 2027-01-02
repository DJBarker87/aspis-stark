import StarkGen.FiatShamir.Discharge.Packing
import StarkGen.FiatShamir.Discharge.LeafLayout

/-! The book reads a challenge key and its ancestors. Current and future
coins are immaterial to the book at this key. In a sequence each earlier
round supplies only its own coordinate. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange (Cell)
open V2.Sound.RO.Exchange.Strict.Sequential (readF readG foldRound quad)
open V2.Sound.IOP.Sequential (sent skip)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {X : Type}

def frame (i : Test) (j : ℕ) : List (Cell X) → Option (GenRoot Bytes X)
  | [] => none
  | ⟨pre, .ask t n p prev root, a⟩ :: cs =>
      if t = i ∧ n = j then some ⟨pre,prev,root,p,a⟩ else frame i j cs
  | _ :: cs => frame i j cs

theorem frame_here (i : Test) (j : ℕ) (p : Pos Bytes X) (cs : List (Cell X)) :
    frame i j (⟨p.pre,.ask i j p.payload p.prev p.root,p.ans⟩ :: cs) =
      some ⟨p.pre,p.prev,p.root,p.payload,p.ans⟩ := by
  rw [frame, ite_eq_left ⟨rfl,rfl⟩]

def payloadAt (cs : List (Cell X)) (i : Test) (j : ℕ) : Bytes :=
  let x := ((frame i j cs).map GenRoot.payload).getD []
  if i = .copy then x else if i.ctorIdx ≤ Test.ood.ctorIdx then x.drop 39 else x.drop 38

def semPolys {n : ℕ} (a : ℕ → Bytes) (r : Fin n → F) (u : F) :
    (d : ℕ) → Fin n → StarkGen.IOP.Short F d
  | 0 => fun _ => ⟨0, by simp⟩
  | d+1 => sent (fun j => skip (d := d) (fun k => readF (a j.val) k.val)) r u

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local notation "S" => StarkGen.IOP.Game (cfgOf d) D₀ excluded
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def answersOf (a : Test → ℕ → Bytes) : StarkGen.IOP.Answers (cfgOf d) F := fun j k =>
  if j.val < (cfgOf d).openings then readF (a .ood 0) (j.val * (cfgOf d).cols + k.val)
  else readF (a .affineBatch 0) ((j.val - (cfgOf d).openings) * (cfgOf d).cols + k.val)

def packet (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded) :
    StarkGen.IOP.Messages c I M F G :=
  let total := readF (a .eta 0) 0
  let inactive := readG (a .kappa 0) 0
  let vals := answersOf d a
  let batch := fun j => StarkGen.IOP.batch c (StarkGen.IOP.γ c D₀ excluded w)
    (fun k => toG (vals j k))
  let initial := (StarkGen.IOP.combined c batch inactive).eval (toG (w .kappa))
  let first := foldRound (a .fold₀ 0) initial
  let second := foldRound ((a .fold₁ 0).drop 32) (first.val.eval (w .fold₀ : G))
  let last := readG (a .finalBatch 0) 0 + toG (w .finalBatch) * readG (a .finalBatch 0) 1
  { base := 0, mask := 0, helpers := 0, V := 0
    total := total
    semantic := semPolys (a .masked) (w .masked) total (cfgOf d).dR
    answers := vals, inactive := inactive
    first := first, second := second
    final := fun j => readG (a .queries 0) j.val
    certificate := sent (fun j => quad (a .finalRounds j.val))
      (StarkGen.IOP.lastPoint c D₀ excluded w) last }

def drawAt (cs : List (Cell X₀)) (i : Test) (j : ℕ) : (S i).coins :=
  ((frame i j cs).bind fun p => genGrouped (packing d reg) i p.answer.2).getD
    (Classical.arbitrary _)

def readTape (cs : List (Cell X₀)) : StarkGen.IOP.Coins c D₀ excluded
  | .masked => fun j => (drawAt d reg cs .masked j.val : Fin (cfgOf d).n → F) j
  | .finalRounds => fun j => (drawAt d reg cs .finalRounds j.val : Fin (cfgOf d).f → F) j
  | i => drawAt d reg cs i 0

def representative (fmt : SeedFormat) (cs : List (Cell X₀)) :
    GenSubmission d reg Bytes X₀ :=
  let a := payloadAt cs
  let publicInput := slice (a .copy 0) (seedPrefix d fmt).length (publicBytes d)
  let empty : GenRoot Bytes X₀ := ⟨[],0,0,[],Classical.arbitrary _⟩
  let root := fun i => (frame i 0 cs).getD empty
  let w := readTape d reg cs
  { pub := publicValue d publicInput
    bit := publicBit publicInput
    ξ := AdjoinRoot.root quintic
    w := w
    roots := ⟨root .copy, root .theta, root .fold₁⟩
    leaves := ⟨fun _ => [], fun _ => [], fun _ => []⟩
    messages := packet d reg a w }

/-- The current key supplies the last payload. Its reply is unavailable.
The book uses completed leaves, obtained by reading each root's own prefix. -/
def dec (fmt : SeedFormat) (_ : Slot (cfgOf d).n (cfgOf d).f)
    (pre : Log Bytes X₀) (k : Key Bytes) : Option (GenSubmission d reg Bytes X₀) :=
  some (representative d reg fmt (⟨pre,k,Classical.arbitrary _⟩ :: readBack pre k))

theorem packet_folds (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded)
    (leaves : GenLeaves I Bytes) :
    let T := genFill (leafLayout d reg) (packet d reg a w) leaves
    V2.Sound.IOP.foldIn T.first.val = StarkGen.IOP.claim c D₀ excluded T w ∧
    V2.Sound.IOP.foldIn T.second.val = StarkGen.IOP.firstOut c D₀ excluded T w := by
  intro T
  exact both_folds (a .fold₀ 0) ((a .fold₁ 0).drop 32)
    (StarkGen.IOP.claim c D₀ excluded T w) (w .fold₀)

#print axioms frame_here
#print axioms packet_folds
#print axioms dec
end StarkGen.FiatShamir.Discharge.Rust
