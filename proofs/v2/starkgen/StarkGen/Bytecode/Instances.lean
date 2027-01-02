import StarkGen.Bytecode.Sound

/-!
# Two descriptions as checks of the semantics

The Fibonacci description of `crates/solmath-stark-air/tests/fib.rs` and the
Poseidon2-chain description of `tests/poseidon_chain.rs`, transcribed with the
register numbers that the builder (`Prog`, registers allocated from 2)
assigns. These statements check that `run`, and therefore `airOf.rows`,
computes the constraints that the tests describe. They are not used by
`registered_sound`.
-/

namespace StarkGen.Bytecode

open StarkGen

variable {F : Type} [CommRing F]

/-! ## Fibonacci -/

/-- `fib_air_uncounted` of `tests/fib.rs`, `N = 8`. -/
def fibCode : List Instr :=
  [.ldcol 2 0 0, .ldcol 3 1 0, .ldcol 4 0 1, .ldcol 5 1 1, .rowsel 6 0, .rowsel 7 255,
   .sub 8 1 7, .sub 9 4 3, .mul 10 8 9, .add 11 2 3, .sub 12 5 11, .mul 13 8 12,
   .ldpub 14 0, .ldpub 15 1, .ldpub 16 2, .sub 17 2 14, .mul 18 6 17, .sub 19 3 15, .mul 20 6 19,
   .sub 21 3 16, .mul 22 7 21, .emit 10, .emit 13, .emit 18, .emit 20, .emit 22]

def fibDesc : Description where
  shape := ⟨8, 2, 1, 0, [.identity, .successor], [0, 1, 2, 3]⟩
  protocol := ⟨13, 21, 8, 64, 3, 16, 10, 0, 9, false, 0, 0, 8, [2, 2], 5, 0, 0, 0⟩
  pubs := [.base, .base, .base]
  consts := []
  poseidon := none
  rowSets := []
  tables := []
  nRegs := 23
  code := fibCode
  domains := .ascii "aspis-stark-air test seed" "aspis-stark-air test opening" 1
  slotNodes := (347, 347, 307)

/-- The five Fibonacci lanes: the two transitions gated by `1 - last`, and
the three boundary conditions gated by the first and last row selectors.
Opening 0 is the identity, opening 1 the successor. -/
theorem fib_lanes (env : Env F) :
    (run fibDesc env).cs =
      [(1 - eqRow env.alpha 8 255) * (env.claims 1 0 - env.claims 0 1),
       (1 - eqRow env.alpha 8 255) * (env.claims 1 1 - (env.claims 0 0 + env.claims 0 1)),
       eqRow env.alpha 8 0 * (env.claims 0 0 - env.pub 0),
       eqRow env.alpha 8 0 * (env.claims 0 1 - env.pub 1),
       eqRow env.alpha 8 255 * (env.claims 0 1 - env.pub 2)] := by
  simp [run, fibDesc, fibCode, step, State.set, State.init, Function.update_apply]

/-- The same lanes as rows of `airOf fibDesc`. -/
theorem fib_rows {B E K I₂ : Type} [Field B] [Field E] [Field K] (pub : ℕ → E) (bit : ℕ → Bool)
    (ξ : E) (D : IOP.Geometry (cfgOf fibDesc) I₂ B E K) (zk : ZkWeights (cfgOf fibDesc) E K)
    (z : IOP.Challenges E) (t : IOP.Trace (cfgOf fibDesc) E) (r : IOP.Row (cfgOf fibDesc))
    (i : Fin (cfgOf fibDesc).lanes) :
    let x : Fin (cfgOf fibDesc).n → E := bitPt (cfgOf fibDesc).n (rowIdx r)
    let env := termEnv pub bit ξ (cfgOf fibDesc).n (chOf (cfgOf fibDesc).n z 0 0 0 0) x (claimsOf fibDesc t x)
    (airOf fibDesc pub bit ξ D zk).rows z t r i =
      ([(1 - eqRow env.alpha 8 255) * (env.claims 1 0 - env.claims 0 1),
       (1 - eqRow env.alpha 8 255) * (env.claims 1 1 - (env.claims 0 0 + env.claims 0 1)),
       eqRow env.alpha 8 0 * (env.claims 0 0 - env.pub 0),
       eqRow env.alpha 8 0 * (env.claims 0 1 - env.pub 1),
       eqRow env.alpha 8 255 * (env.claims 0 1 - env.pub 2)] : List E).getD i.val 0 := by
  intro x env
  show (run fibDesc env).cs.getD i.val 0 = _
  rw [fib_lanes]

/-! ## Poseidon2 chain -/

/-- The first instructions of `chain_air_uncounted`: the state `z` (columns
0 to 23, identity opening), the quad-step witnesses `u` (columns 24 to 26),
the successor state `s`, the selector blocks `hi`, `lo`, and `POS2` with rate
0 and activity register 1. -/
def chainLoads : List Instr :=
  [.ldcols 2 0 24 0, .ldcols 26 24 3 0, .ldcols 29 0 24 1, .selprod 53 0 4, .selprod 69 4 4]

def chainEmits : List Instr := [.emit 85, .emit 86, .emit 87, .emit 88, .emit 89, .emit 90, .emit 91]

/-- The rest of `chain_air_uncounted`: the copy, first-row and output-row
selectors, the 24 state differences, and the eighteen `PMA` lanes. -/
def chainTail : List Instr :=
  [.sum 92 [80, 81, 82, 83, 84], .mul 93 68 84, .sub 94 92 93, .rowsel 95 0, .rowsel 96 251] ++
  (List.range 24).flatMap (fun i =>
    [.sub (97 + 5 * i) (29 + i) (2 + i), .ldpub (98 + 5 * i) i, .sub (99 + 5 * i) (2 + i) (98 + 5 * i),
     .ldpub (100 + 5 * i) (24 + i), .sub (101 + 5 * i) (2 + i) (100 + 5 * i)]) ++
  (List.range 3).flatMap (fun k => (List.range 6).flatMap fun g =>
    let sel := 94 + k
    let v := fun j => 97 + 2 * k + 5 * j
    [.pma (217 + 6 * k + g) 0 sel (v (4 * g)) (v (4 * g + 1)) (v (4 * g + 2)) (v (4 * g + 3)),
     .emit (217 + 6 * k + g)])

def chainCode : List Instr := chainLoads ++ .pos2 85 2 29 2 26 1 69 0 :: chainEmits ++ chainTail

/-- The chain description for Poseidon2 constants `P`. -/
def chainDesc (P : Poseidon2) : Description where
  shape := ⟨8, 27, 1, 0, [.identity, .successor], [0, 1, 2, 3]⟩
  protocol := ⟨13, 21, 8, 64, 3, 16, 27, 0, 9, false, 0, 0, 8, [2, 2], 25, 0, 0, 0⟩
  pubs := List.replicate 48 .base
  consts := []
  poseidon := some P
  rowSets := []
  tables := []
  nRegs := 235
  code := chainCode
  domains := .ascii "aspis-stark-air test seed" "aspis-stark-air test opening" 1
  slotNodes := (347, 347, 307)

theorem foldl_cs (d : Description) (env : Env F) :
    ∀ (l : List Instr) (s : State F), ∃ u, (l.foldl (step d env) s).cs = s.cs ++ u
  | [], s => ⟨[], by simp⟩
  | ins :: l, s => by
    obtain ⟨u, hu⟩ := foldl_cs d env l (step d env s ins)
    rw [List.foldl_cons, hu, cs_step]
    cases ins <;> first | exact ⟨_, List.append_assoc _ _ _⟩ | exact ⟨u, rfl⟩

theorem chain_loads (P : Poseidon2) (env : Env F) (i : ℕ) :
    (chainLoads.foldl (step (chainDesc P) env) State.init).regs i =
      if 69 ≤ i ∧ i < 69 + 2 ^ 4 then selprodAt env.alpha 4 4 (i - 69)
      else if 53 ≤ i ∧ i < 53 + 2 ^ 4 then selprodAt env.alpha 0 4 (i - 53)
      else if 29 ≤ i ∧ i < 29 + 24 then env.claims 1 (0 + (i - 29))
      else if 26 ≤ i ∧ i < 26 + 3 then env.claims 0 (24 + (i - 26))
      else if 2 ≤ i ∧ i < 2 + 24 then env.claims 0 (0 + (i - 2))
      else (State.init : State F).regs i := rfl

/-- The first seven lanes of the chain are the seven `POS2` outputs on the
claims: state `z` and input `x` the identity claims of columns 0 to 23,
target `s` the successor claims, witnesses `u` columns 24 to 26, activity 1,
local-row selectors `SELPROD(4, 4)`, rate 0. -/
theorem chain_lanes (P : Poseidon2) (env : Env F) :
    (run (chainDesc P) env).cs.take 7 =
      List.ofFn (pos2Out P env.xi (fun i => env.claims 0 i) (fun i => env.claims 1 i)
        (fun i => env.claims 0 i) (fun i => env.claims 0 (24 + i)) 1
        (fun i => selprodAt env.alpha 4 4 i) 0) := by
  have hZ : (fun i : Fin 24 => (chainLoads.foldl (step (chainDesc P) env) State.init).regs (2 + ↑i)) =
      fun i : Fin 24 => env.claims 0 ↑i := by
    funext i; have := i.isLt; rw [chain_loads]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  have hS : (fun i : Fin 24 => (chainLoads.foldl (step (chainDesc P) env) State.init).regs (29 + ↑i)) =
      fun i : Fin 24 => env.claims 1 ↑i := by
    funext i; have := i.isLt; rw [chain_loads]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  have hU : (fun i : Fin 3 => (chainLoads.foldl (step (chainDesc P) env) State.init).regs (26 + ↑i)) =
      fun i : Fin 3 => env.claims 0 (24 + ↑i) := by
    funext i; have := i.isLt; rw [chain_loads]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2; omega
  have hL : (fun i : Fin 16 => (chainLoads.foldl (step (chainDesc P) env) State.init).regs (69 + ↑i)) =
      fun i : Fin 16 => selprodAt env.alpha 4 4 ↑i := by
    funext i; have := i.isLt; rw [chain_loads, if_pos (by omega)]
    congr 1; omega
  have h1 : (chainLoads.foldl (step (chainDesc P) env) State.init).regs 1 = 1 := by
    rw [chain_loads]; rfl
  obtain ⟨u, hu⟩ := foldl_cs (chainDesc P) env chainTail
    ((chainLoads ++ .pos2 85 2 29 2 26 1 69 0 :: chainEmits).foldl (step (chainDesc P) env) State.init)
  unfold run
  rw [show (chainDesc P).code = (chainLoads ++ .pos2 85 2 29 2 26 1 69 0 :: chainEmits) ++ chainTail by
    simp [chainDesc, chainCode], List.foldl_append, hu]
  rw [List.foldl_append, List.foldl_cons]
  generalize hs5 : chainLoads.foldl (step (chainDesc P) env) State.init = s5 at hZ hS hU hL h1
  have hc5 : s5.cs = [] := by rw [← hs5]; rfl
  have hpos : step (chainDesc P) env s5 (.pos2 85 2 29 2 26 1 69 0) =
      s5.setBlock 85 7 (fun g => if h : g < 7 then
        pos2Out P env.xi (fun i : Fin 24 => s5.regs (2 + ↑i)) (fun i : Fin 24 => s5.regs (29 + ↑i))
          (fun i : Fin 24 => s5.regs (2 + ↑i)) (fun i : Fin 3 => s5.regs (26 + ↑i)) (s5.regs 1)
          (fun i : Fin 16 => s5.regs (69 + ↑i)) 0 ⟨g, h⟩ else 0) := rfl
  rw [hpos, hZ, hS, hU, hL, h1]
  simp only [chainEmits, List.foldl_cons, List.foldl_nil, step, State.setBlock, hc5]
  simp [List.ofFn_succ]

/-! ## The payment description

The bridge that the payment instantiation needs is the equality of
`airOf payment_description` with the hand-written payment `Air` at the
payment configuration: for every trace and all coins,

* `rows z t r i` equals the payment's lane `i` (seven `POS2` lanes, the 24
  payment lanes, then the two `LOGUP` lanes, the order of
  `crates/aspis-stark-air-payment-tests/tests/payment/mod.rs`);
* `sums t j` equals the payment's helper sum `j`;
* `link t i` equals the payment's copy difference `i`;
* `terminal` equals the payment's `terminalAt`.

Proving it needs: the payment description transcribed into Lean from
`payment_air()` (as `fibCode` and `chainCode` are here); `fib_lanes`-style
lemmas per group of lanes, proved through register-window lemmas such as
`chain_loads` rather than by unfolding all instructions at once (the payment
program has several hundred instructions); the identification of
`pos2Out` with the payment's Poseidon2 round functions
(`lean436/P6/Payment.lean`); and of `logupOut` with its `LogUp` lanes
(`lean436/P6/Copy.lean`). The rows of the payment `Air` in `StarkGen` are
being written by the payment instantiation job, so the statement is stated
in `BYTECODE.md` rather than here.
-/

end StarkGen.Bytecode
