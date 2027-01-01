import StarkGen.Bytecode.PaymentTerminal

/-! The bytecode side of the NK comparison. The NK model counts links
by tag and uses coefficient order for the trace. -/
open Polynomial Finset
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode.Payment
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description

/-- Split the three digits of the tail, leaving the other two explicit. -/
def split : Fin 64 ≃ (Fin 4 × Fin 4) × Fin 4 :=
  (finProdFinEquiv (m := 16) (n := 4)).symm.trans
    (Equiv.prodCongr (finProdFinEquiv (m := 4) (n := 4)).symm (Equiv.refl _))

def swap : ((Fin 64 × Fin 4) × Fin 4) → ((Fin 64 × Fin 4) × Fin 4) :=
  fun r => ((split.symm ((r.1.2,r.2),(split r.1.1).2),
    (split r.1.1).1.1),(split r.1.1).1.2)

theorem swap_twice : Function.Involutive swap := by
  rintro ⟨⟨t,a⟩,b⟩
  simp only [swap,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]

/-- The digit permutation [3,4,2,0,1] in Shape, as in P6/Poseidon.perm. -/
def tau : IOP.Row cfg ≃ IOP.Row cfg := swap_twice.toPerm swap

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

/-- Read a coefficient-ordered trace in logical row order. -/
def logical {n : ℕ} (t : Fin n → IOP.Row cfg → E) := fun j r => t j (tau r)

/-- Reindex all nine fields for comparison. The three exception caps
do not occur in any field type. D.circle must use logical row order. -/
def toNK (reg : Registered pay) (A : IOP.Air cfg I₂ E K) : IOP.Air nkShape I₂ E K where
  terminal z θ y μ η x a := A.terminal z θ y μ η x (show Fin 4 → Fin 30 → E from a)
  weight x pts j r := A.weight x pts (show Fin 7 from j) (tau.symm r)
  inactive r := A.inactive (tau.symm r)
  finalEval u r := A.finalEval (show Fin 64 → K from u) r
  queryWeight i j := A.queryWeight i (show Fin 64 from j)
  rows z t r i := A.rows z (logical t) (tau.symm r) (show Fin 33 from i)
  sums t i := A.sums (logical t) (show Fin 4 from i)
  maskTotal t := A.maskTotal (logical t)
  link t i := A.link (logical t) ((linkOrder reg).symm i)

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)
  (zk : ZkWeights cfg E K)

def rowEnv (z : IOP.Challenges E) (t : IOP.Trace cfg E) (r : IOP.Row cfg) :=
  let x := bitPt (cfgOf payment_description).n (rowIdx r)
  termEnv pub bit ξ (cfgOf pay).n (chOf (cfgOf pay).n z 0 0 0 0) x (claimsOf pay t x)

def helper (e : Env E) (j : ℕ) :=
  if j = 0 then e.claims 0 27 else if j = 1 then (1-active e) * e.claims 0 27
  else if j = 2 then e.claims 0 28 else if j = 3 then (1-active e) * e.claims 0 28 else 0

/-- All references to the instruction fold in the row and terminal formulas
are confined to the 24 packed values. -/
def expanded (reg : Registered pay) : IOP.Air nkShape I₂ E K where
  terminal := terminalAt pub bit ξ
  weight x pts j r := (airOf pay pub bit ξ D zk).weight x pts (show Fin 7 from j) (tau.symm r)
  inactive r := zk.inactive (tau.symm r)
  finalEval := V2.Sound.IOP.Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows z t r i := (lanes (rowEnv pub bit ξ z (logical t) (tau.symm r))).getD i.val 0
  sums t j := ∑ r : IOP.Row cfg, helper (rowEnv pub bit ξ ((0,0),0,0) (logical t) r) j.val
  maskTotal t := ∑ b : Fin 10 → Bool, maskAt pay zk (logical t) (boolPt b)
  link t i :=
    let k := (linkOrder reg).symm i
    let a := pairEntry pay (c := cfg) k
    if pairOn pay (c := cfg) bit k then
      fingerprint pay (logical t) a - fingerprint pay (logical t) (partner pay a)
    else 0

theorem payment_rows_eq (reg : Registered pay) :
    (airOf pay pub bit ξ D zk).rows =
      fun z t r i => (lanes (rowEnv pub bit ξ z t r)).getD i.val 0 := by
  funext z t r i
  simp only [airOf,padding,show payment_description.masked = false from rfl,Bool.false_and,Bool.false_eq_true,ite_false,payment_lanes _ reg,rowEnv]

theorem payment_sums_eq (reg : Registered pay) :
    (airOf pay pub bit ξ D zk).sums =
      fun t j => ∑ r : IOP.Row cfg, helper (rowEnv pub bit ξ ((0,0),0,0) t r) j.val := by
  funext t j
  simp only [airOf,padding,show payment_description.masked = false from rfl,Bool.false_and,Bool.false_eq_true,ite_false,payment_helpers _ reg,rowEnv,helper]

theorem payment_link_eq [Fintype E] (hf : Nat.card E = (2^31-1)^5) (reg : Registered pay) :
    (airOf pay pub bit ξ D zk).link =
      fun t i => if pairOn pay bit i then
        fingerprint pay t (pairEntry pay i) - fingerprint pay t (partner pay (pairEntry pay i))
      else 0 := by
  funext t i
  have p := pair_data reg.1 reg.2.1 (by change 1 ≠ 0; omega)
  rw [links_of]
  simp only [enabled_iff p hf]
  rfl

theorem payment_bridge [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (reg : Registered pay) (scope : Scope pay) :
    toNK reg (airOf pay pub bit ξ D zk) = expanded pub bit ξ D zk reg := by
  unfold toNK
  rw [terminal_eq pub bit ξ D zk reg scope, payment_rows_eq pub bit ξ D zk reg,
    payment_sums_eq pub bit ξ D zk reg, payment_link_eq pub bit ξ D zk hf reg]
  rfl

/-- The equality to instantiate with the hand-written 139-link NK AIR. -/
def NKBridge (reg : Registered pay) (hand : IOP.Air nkShape I₂ E K) : Prop :=
  toNK reg (airOf pay pub bit ξ D zk) = hand

#print axioms tau
#print axioms payment_bridge
end StarkGen.Bytecode.Payment
