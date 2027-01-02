import StarkGen.Bytecode.Rounds

open Polynomial Finset
open scoped Classical
open V2.Sound
open V2.Sound.IOP (dot boundary fold dual channels Basis Block Lane foldIn Recorded keep unpack
  collect linear_pair ChecksRow allZero)

set_option linter.unusedSectionVars false
noncomputable section

namespace StarkGen.IOP

variable {B E K : Type} [Field B] [Field E] [Field K]
variable (cfg : Config)
variable {I₂ : Type} [Fintype I₂] (D : Geometry cfg I₂ B E K) (A : Air cfg I₂ E K)
  (m : Finset E) [Nonempty (Outside m)] [Nonempty (Sample cfg I₂)]
  [Fintype E] [Fintype K] (T : Messages cfg I₂ B E K) (w : Coins cfg D m)
variable (p : Strategy (Game cfg D m))

open StarkGen.Bytecode (Slice trueClaims partialSum)

/-- Which evaluations the fixed strategy puts into its polynomial list.
The strategy need not know the bytecode. Its input is the terminal
functional on the true openings, subject to its degree budget. -/
structure SemanticRecording (bits : Bits cfg ≃ Row cfg) (v : Tuple cfg E) : Prop where
  row : ChecksRow (msg cfg D m w p .theta : Polys E cfg.L (cfg.lanes - 1)) (rowPoly cfg D A m w v)
  eq : ∀ i, ChecksRow ((msg cfg D m w p .equality : Sequence E E cfg.n cfg.L 1) i
    (prefixAt i (w .equality : Fin cfg.n → E)))
    (erasePoly (w .equality) (table cfg D A m w bits v) i)
  sums : Recorded (msg cfg D m w p .mu : Polys E cfg.L cfg.helpers) (helperPoly cfg D A m w bits v)
  total : Recorded (msg cfg D m w p .eta : Polys E cfg.L 1) (totalError cfg D A m T w bits v)
  sent : ∀ i, (msg cfg D m w p .masked : Rounds E cfg.n cfg.L cfg.dR).sent i
    (prefixAt i (w .masked : Fin cfg.n → E)) = T.semantic i
  recorded : ∀ f : (Fin cfg.n → E) → E,
    (∀ α pts, f α = A.terminal (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) α
      (trueClaims cfg D A (data cfg D v) α pts)) →
    (∀ r i, Slice cfg.dR (fun t => f (Function.update r i t))) →
    ∃ j, ∀ i t, ((msg cfg D m w p .masked : Rounds E cfg.n cfg.L cfg.dR).truth
      i j (prefixAt i (w .masked : Fin cfg.n → E))).val.eval t =
        partialSum f (i.val+1) (Function.update (w .masked : Fin cfg.n → E) i t)

variable (bits : Bits cfg ≃ Row cfg) (layout : BaseTrace cfg E → Links cfg E)

/-- Tape and strategy obligations. The two degree bounds required by
the strategy are inputs to its obligations, supplied by the AIR proof. -/
structure ProtocolFields : Prop where
  oracles : Oracles cfg D m T w p
  residuals : Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (left cfg D m T w)) ∧
    Recorded (msg cfg D m w p .residual : Polys K 2 (cfg.q - 1))
      (residual cfg D m w (right cfg D m T w))
  pair : Recorded (msg cfg D m w p .finalBatch : Polys K 1 1) (lastError cfg D A m T w)
  partialSums : ∃ t : Fin cfg.f → K[X],
    ChainN t (lastPoint cfg D m w) (dot T.final (lastWeight cfg D A m w))
      (A.finalEval T.final (lastPoint cfg D m w) *
        A.finalEval (lastWeight cfg D A m w) (lastPoint cfg D m w)) ∧
    ∀ i, Recorded ((msg cfg D m w p .finalRounds : Sequence E K cfg.f 1 2) i
      (prefixAt i (w .finalRounds : Fin cfg.f → E))) ((T.certificate i).val - t i)
  opening : OpeningTests cfg D A m T w p
  semantic : ∀ v, listed cfg D T v → InCode cfg D v → SemanticRecording cfg D A m T w p bits v
  tests : (∀ t i, ((layout t).src i).natDegree ≤ cfg.dLink ∧
    ((layout t).dst i).natDegree ≤ cfg.dLink) → ∀ u, projectedList cfg D T u →
    let L := layout (fun j => D.read (u j))
    (∃ i, L.broken i) → ∃ i, L.broken i ∧ ∃ j,
      let pair := (msg cfg D m w p .copy : Copies E cfg.L (cfg.links * cfg.dLink) (4 * cfg.links)) j
      L.Trial i pair.1 ∧ L.Trial i pair.2

end StarkGen.IOP

namespace StarkGen.Bytecode
open StarkGen.IOP
variable {B E K I₂ : Type} [Field B] [Field E] [Field K] {d : Description}
    [Fintype E] [Fintype K] [Fintype I₂]
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E)
    (D : Geometry (cfgOf d) I₂ B E K) (zk : ZkWeights (cfgOf d) E K)
    (m : Finset E) [Nonempty (Outside m)] [Nonempty (StarkGen.Sample (cfgOf d) I₂)]
    (T : Messages (cfgOf d) I₂ B E K) (w : Coins (cfgOf d) D m)
    (p : Strategy (Game (cfgOf d) D m))

theorem semantic_of (hf : Nat.card E = (2^31-1)^5) (hreg : Registered d) (scope : Scope d)
    (mask : MaskDegree zk) (v : Tuple (cfgOf d) E)
    (record : SemanticRecording (cfgOf d) D (airOf d pub bit ξ D zk) m T w p
      (rowBits (dim hreg.1)).symm v) :
    SemanticTests (cfgOf d) D (airOf d pub bit ξ D zk) m T w p (rowBits (dim hreg.1)).symm v := by
  let c := cfgOf d
  let f := summand pub bit ξ (data c D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) zk
  obtain ⟨j,hj⟩ := record.recorded f
    (terminal_value pub bit ξ _ _ _ _ _ _ D zk hreg.2.1)
    (summand_degree pub bit ξ _ _ _ _ _ _ zk hreg.1 scope.2.2.2.1 mask)
  refine ⟨record.row,record.eq,record.sums,record.total,record.sent,j,?_⟩
  have two : (2:E) ≠ 0 := by simpa using natCast_ne_zero hf 2 (by omega) (by omega)
  have hn : 0 < c.n := lt_of_lt_of_le (by omega) (dim hreg.1)
  have chain := recorded_chain two hn f (w .masked)
    (fun i => ((msg c D m w p .masked : Rounds E c.n c.L c.dR).truth
      i j (prefixAt i (w .masked : Fin c.n → E))).val) hj
  unfold f at chain
  erw [boolean_total pub bit ξ (data c D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) D zk hreg.1 hreg.2.1 scope.1 scope.2.1,
    terminal_value pub bit ξ _ _ _ _ _ _ D zk hreg.2.1 _ (points c D m w)] at chain
  exact chain

#print axioms semantic_of
end StarkGen.Bytecode
