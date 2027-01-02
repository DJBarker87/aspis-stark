import StarkGen.FiatShamir.Discharge.LiftLeaves
import StarkGen.FiatShamir.Discharge.Restore
import StarkGen.FiatShamir.Discharge.Acceptance

/-! The byte extractor uses the verifier's receipt and the oracle trace.
No unqueried oracle value or private tape is an input. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete

noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

open StarkGen.IOP in
theorem extract_congr {cfg : StarkGen.Config} {I₂ B E K : Type} [Field B] [Field E]
    [Field K] [Fintype I₂] [Fintype E] [Fintype K] (D : StarkGen.IOP.Geometry cfg I₂ B E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample cfg I₂)]
    (s : Scan I₂) (p : Row cfg ≃ Row cfg) (R : Relation cfg B E)
    {T T' : Messages cfg I₂ B E K} {w v : Coins cfg D m}
    (base : T.base = T'.base) (helpers : T.helpers = T'.helpers) (mask : T.mask = T'.mask)
    (fold : T.V = T'.V) (last : T.final = T'.final) (g : w .affineBatch = v .affineBatch)
    (a : w .fold₀ = v .fold₀) (b : w .fold₁ = v .fold₁) :
    extract cfg D m T w s p R = extract cfg D m T' v s p R := by
  have bw : Bword cfg D m T w = Bword cfg D m T' v := by
    funext i
    simp only [Bword, γ, word, g, base, helpers, mask]
  have same : saved cfg D m T w s = saved cfg D m T' v s := by
    unfold saved
    congr 1
    ext i
    unfold support
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [left, right, rightValue, U, Vchan, bw, fold, last, a, b]
  have decEq (S) : decode cfg D T S = decode cfg D T' S := by
    funext j r
    unfold decode solve observation
    rw [base]
  simp only [extract, same, decEq]

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def receiptCoins (r : Receipt) : StarkGen.IOP.Coins c D₀ excluded
  | .affineBatch => fun j => r.affine.getD (j.val+1) 0
  | .fold₀ => r.alpha
  | .fold₁ => r.beta
  | _ => Classical.arbitrary _

def publicRelation (zk : ZkWeights c F G) (pub : List Bytes) :=
  relOf d (publicValue d pub.flatten) (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ zk

def recover (fmt : SeedFormat) (zk : ZkWeights c F G) (pub : List Bytes)
    (t : Trace) (r : Receipt) : Option (StarkGen.IOP.Witness c M) :=
  let T := { zeroMessages c I M F G with final := fun j => readG r.final j.val }
  let leaves := byteLeaves d reg fmt t r.first r.second r.folded
  StarkGen.IOP.extract c D₀ excluded (genFill (leafLayout d reg) T leaves)
    (receiptCoins d reg r) (lineScan d reg) (logicalRows reg).symm (publicRelation d reg zk pub)

theorem recover_eq {u : User} {L : ℕ} {fmt : SeedFormat} {t : Trace}
    {l : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
    (lift : GenLift d reg fmt fieldEnum u L t l) (ok : Clean (fun _ _ _ => False) l)
    (zk : ZkWeights c F G) (pub : List Bytes)
    (roots : GenRoots Bytes (GenRaw (genSchedule d reg fieldEnum)))
    (h₁ : roots.first.absorbed l .copy) (h₂ : roots.second.absorbed l .theta)
    (h₃ : roots.folded.absorbed l .fold₁)
    (T : StarkGen.IOP.Messages c I M F G) (w : StarkGen.IOP.Coins c D₀ excluded)
    (g : List G) (msg : Bytes)
    (hg : w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0))
    (hf : T.final = fun j => readG msg j.val) :
    StarkGen.IOP.extract c D₀ excluded
      (genFill (leafLayout d reg) T (genComplete (leafLayout d reg) roots)) w
      (lineScan d reg) (logicalRows reg).symm (publicRelation d reg zk pub) =
    recover d reg fmt zk pub t
      ⟨roots.first.digest, roots.second.digest, roots.folded.digest, g, w .fold₀, w .fold₁, msg⟩ := by
  rw [complete_bytes d reg ok fmt t roots h₁ h₂ h₃ (lift_tree lift)]
  unfold recover
  apply extract_congr
  · rfl
  · rfl
  · rfl
  · rfl
  · exact hf
  · exact hg
  · rfl
  · rfl

def byteExtract (id : Digest) (magic : Bytes) (pub : List Bytes) (proof : Bytes) (t : Trace) :=
  (verifyReport d id magic pub proof (fun x => t.lookup x)).bind
    (recover d reg (.bound id) (verifierZk d) pub t)

def Failure (id : Digest) (magic : Bytes) (t : Trace) : Prop :=
  ∃ pub proof, Accepts d id magic pub proof t ∧
    ¬ ∃ a, byteExtract d reg id magic pub proof t = some a ∧
      StarkGen.IOP.Valid c (publicRelation d reg (verifierZk d) pub) a

#print axioms extract_congr
#print axioms recover_eq
#print axioms Failure
end StarkGen.FiatShamir.Discharge.Rust
