import StarkGen.FiatShamir.Discharge.Reader

/-! Reduce the packet decision to scalar checks. A missing linear
coefficient is restored from the previous round's value. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.IOP.Sequential (running sent skip)
open V2.Sound.RO.Exchange.Strict.Sequential (quad readF readG)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem sent_iff {K : Type} [Field K] {n d : ℕ}
    (a : Fin n → V2.Sound.IOP.Short K (d+1)) (r : Fin n → K) (u z : K) :
    StarkGen.IOP.ChainN (fun i => (sent a r u i).val) r u z ↔ running a r u n = z := by
  have p := sent_chain a r u
  refine ⟨fun h => ?_, fun he => he ▸ p⟩
  by_cases hn : n = 0
  · exact (p.empty hn).symm.trans (h.empty hn)
  · exact (p.last (by omega)).symm.trans (h.last (by omega))

def semEnd {n : ℕ} (a : ℕ → Bytes) (r : Fin n → F) (u : F) (d : ℕ) : F :=
  running (fun j => skip (d := d-1) (fun k => readF (a j.val) k.val)) r u n

theorem sem_iff {n : ℕ} (a : ℕ → Bytes) (r : Fin n → F) (u z : F) (d : ℕ) (hd : 0 < d) :
    StarkGen.IOP.ChainN (fun i => (semPolys a r u d i).val) r u z ↔ semEnd a r u d = z := by
  cases d with
  | zero => omega
  | succ d => exact sent_iff (fun j => skip (d := d) (fun k => readF (a j.val) k.val)) r u z

theorem degree_pos {d : Description} (reg : Registered d) : 0 < (cfgOf d).dR := by
  have h := reg.1
  simp only [validOk, protocolOk, Bool.and_eq_true, decide_eq_true_eq] at h
  change 0 < d.protocol.sumcheckDegree
  omega

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

def certStart (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded) : G :=
  readG (a .finalBatch 0) 0 + toG (w .finalBatch) * readG (a .finalBatch 0) 1

open StarkGen.IOP in
theorem packet_accept_iff (a : Test → ℕ → Bytes) (w : Coins c D₀ excluded)
    (leaves : GenLeaves I Bytes) (A : Air c I F G)
    (start : certStart d reg a w =
      lastClaim c D₀ excluded (genFill (leafLayout d reg) (packet d reg a w) leaves) w) :
    let T := genFill (leafLayout d reg) (packet d reg a w) leaves
    let r := lastPoint c D₀ excluded w
    Accept c D₀ A excluded T w ↔
      semEnd (a .masked) (w .masked) T.total (cfgOf d).dR = terminal c D₀ A excluded w T.answers ∧
      (∀ i j : Fin (cfgOf d).k, i ≠ j → points c D₀ excluded w i ≠ points c D₀ excluded w j) ∧
      (residual c D₀ excluded w (left c D₀ excluded T w)).eval (rho c D₀ excluded w) = 0 ∧
      running (fun j => quad (a .finalRounds j.val)) r (certStart d reg a w) (cfgOf d).f =
        A.finalEval T.final r * A.finalEval (lastWeight c D₀ A excluded w) r := by
  intro T r
  have sem := sem_iff (a .masked) (w .masked) T.total
    (terminal c D₀ A excluded w T.answers) _ (degree_pos reg)
  have cert := sent_iff (fun j => quad (a .finalRounds j.val)) r (certStart d reg a w)
    (A.finalEval T.final r * A.finalEval (lastWeight c D₀ A excluded w) r)
  have folds := packet_folds d reg a w leaves
  change certStart d reg a w = lastClaim c D₀ excluded T w at start
  constructor
  · intro h
    refine ⟨sem.mp h.semantic,h.distinct,h.check,cert.mp ?_⟩
    have hf := h.final
    rw [← start] at hf
    exact hf
  · rintro ⟨hs,ho,hq,hf⟩
    refine ⟨sem.mpr hs,ho,folds.1,folds.2,hq,?_⟩
    rw [← start]
    exact cert.mpr hf

#print axioms sent_iff
#print axioms sem_iff
#print axioms packet_accept_iff
end StarkGen.FiatShamir.Discharge.Rust
