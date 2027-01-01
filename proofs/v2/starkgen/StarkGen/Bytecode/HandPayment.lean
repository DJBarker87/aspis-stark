import StarkGen.Bytecode.PackedEquality
import StarkGen.Bytecode.Model
import StarkGen.NKBound

open Polynomial Finset V2.Sound
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode.Payment
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

def handLanes (e : Env E) :=
  List.ofFn (posLanes e) ++ Hand.arithmetic e ++ [copyLane e 0,copyLane e 1]

theorem hand_lanes : lanes (E := E) = handLanes := by
  funext e
  rw [lanes, Hand.arithmetic_eq]
  rfl

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)
    (zk : ZkWeights cfg E K)

def handTerminal (z : IOP.Challenges E) (θ : E) (y : Fin 10 → E) (μ η : E)
    (x : Fin 10 → E) (a : Fin 4 → Fin 30 → E) :=
  let e := termEnv pub bit ξ 10 (chOf 10 z θ y μ η) x (claims a)
  let eq := ∏ i, ((1-y i)*(1-x i)+y i*x i)
  let comp := (ofFn 33 (fun i => (handLanes e).getD i.val 0)).eval θ
  a 3 29 + η * (eq * comp + (μ + μ^2*(1-active e))*(a 0 27 + μ^2*a 0 28))

/-- Logical row order, producer order. The last three columns are H1, H2, D. -/
def handLogical : IOP.Air cfg I₂ E K where
  terminal := handTerminal pub bit ξ
  weight x pts j r :=
    if j.val < 3 then D.e (openW (payment_description.openingAt j.val) x r)
    else if h : j.val < 4 then D.e (zk.weight x r)
    else
      let t := pts ⟨j.val - 4, by have hj : j.val < 7 := j.isLt; change _ < 3; omega⟩
      basisWeight D.circle (D.e t) r / D.e ((1 + t ^ 2) ^ 512)
  inactive := zk.inactive
  finalEval := V2.Sound.IOP.Cube.evaluate 6
  queryWeight i := basisWeight D.last (D.nodes.z i)
  rows z t r i := (handLanes (rowEnv pub bit ξ z t r)).getD i.val 0
  sums t j := ∑ r : IOP.Row cfg, helper (rowEnv pub bit ξ ((0,0),0,0) t r) j.val
  maskTotal t := ∑ b : Fin 10 → Bool, maskAt pay zk t (boolPt b)
  link t i :=
    let a := pairEntry pay (c := cfg) i
    if pairOn pay (c := cfg) bit i then
      fingerprint pay t a - fingerprint pay t (partner pay a)
    else 0

/-- Coefficient order and nullifier-key tag order. -/
def hand (reg : Registered pay) : IOP.Air nkShape I₂ E K :=
  toNK reg (handLogical pub bit ξ D zk)

private theorem air_ext {c : Config} {a b : IOP.Air c I₂ E K}
    (t : a.terminal = b.terminal) (w : a.weight = b.weight)
    (i : a.inactive = b.inactive) (f : a.finalEval = b.finalEval)
    (q : a.queryWeight = b.queryWeight) (r : a.rows = b.rows)
    (s : a.sums = b.sums) (m : a.maskTotal = b.maskTotal) (l : a.link = b.link) : a = b := by
  cases a; cases b
  simp only at *
  subst_vars
  rfl

theorem hand_logical [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (reg : Registered pay) (scope : Scope pay) :
    airOf pay pub bit ξ D zk = handLogical pub bit ξ D zk := by
  have terminal := terminal_eq pub bit ξ D zk reg scope
  unfold terminalAt at terminal
  rw [hand_lanes] at terminal
  have rows := payment_rows_eq pub bit ξ D zk reg
  rw [hand_lanes] at rows
  apply air_ext
  · simp only [handLogical]; exact terminal
  · funext x pts j r
    simp only [airOf,handLogical]
    rfl
  · rfl
  · rfl
  · rfl
  · simp only [handLogical]; exact rows
  · simp only [handLogical]; exact payment_sums_eq pub bit ξ D zk reg
  · rfl
  · simp only [handLogical]; exact payment_link_eq pub bit ξ D zk hf reg

theorem hand_bridge [Fintype E] (hf : Nat.card E = (2^31-1)^5)
    (reg : Registered pay) (scope : Scope pay) :
    NKBridge pub bit ξ D zk reg (hand pub bit ξ D zk reg) :=
  congrArg (toNK reg) (hand_logical pub bit ξ D zk hf reg scope)

/-- Registration supplies the link permutation. The lane identities
themselves need neither the finite field size nor the scope walk. -/
theorem expanded_eq_hand (reg : Registered pay) :
    expanded pub bit ξ D zk reg = hand pub bit ξ D zk reg := by
  apply air_ext
  · funext z θ y μ η x a
    simp only [expanded,hand,toNK,handLogical,terminalAt,handTerminal,hand_lanes]
  · funext x pts j r
    simp only [expanded,hand,toNK,handLogical,airOf]
    rfl
  · rfl
  · rfl
  · rfl
  · funext z t r i
    simp only [expanded,hand,toNK,handLogical,hand_lanes]
  · funext t j
    simp only [expanded,hand,toNK,handLogical]
  · rfl
  · rfl

def handRelation : IOP.Relation cfg B E where
  width := width pay
  lane := Fin.castLEEmb (min_le_left _ _)
  lanes a r j :=
    (handLogical pub bit ξ D zk).rows ((0,0),0,0)
      (fun col row => if h : col.val < (cfg).base then D.b (a ⟨col.val,h⟩ row) else 0) r
      (Fin.castLE (min_le_left _ _) j)
  copies a := (handLogical pub bit ξ D zk).link (IOP.liftTrace cfg D a)

theorem hand_width (reg : Registered pay) : (handRelation pub bit ξ D zk).width = 31 := by
  change width pay = 31
  rw [width,tag_count reg.1]
  rfl

#print axioms hand_lanes
#print axioms expanded_eq_hand
#print axioms hand_bridge
#print axioms hand_logical
#print axioms hand_width
end StarkGen.Bytecode.Payment
