import StarkGen.Bytecode.SeededOracle

/-! Error mapping and retry control flow of air.rs and prove.rs.
The oracle is fixed for the entire invocation. The private read log is
separate from the result returned to the caller. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded.Control
open V2.ZK
open V2.Sound.RO (Digest radix)
open V2.Sound (F)
open scoped Classical V2.Sound.Concrete

inductive Error
  | config | shape | nonCanonical | evaluator | unsatisfied (round : ℕ)
  | finalCheck | transcript | guard | slot | helpers | rejected

variable {R : Type}

def publish : Except Error R → Except Error R
  | .error .rejected | .error .transcript => .error .guard
  | x => x

abbrev Log := List (Bytes × Digest)
abbrev Trial (R : Type) := Oracle → Digest → Except Error R × List Bytes

def recordReads (f : Oracle) (ks : List Bytes) : Log := ks.map fun k => (k, f k)

def retryKey (domain : Bytes) (master : Digest) (k : ℕ) := domain ++ word master ++ [k]

variable (f : Oracle) (master : Digest) (domain : Bytes) (trial : Trial R)

def seed (k : ℕ) := if k = 0 then master else f (retryKey domain master k)

def requests (k : ℕ) : List Bytes :=
  (if k = 0 then [] else [retryKey domain master k]) ++ (trial f (seed f master domain k)).2

/-- A call of prove_retrying begins at k = 0 with a u8 budget.
The callback may read any keys, including ones used in earlier attempts. -/
def loop : ℕ → ℕ → Log → Except Error (R × ℕ) × Log
  | 0, _, log => (.error .rejected, log)
  | fuel+1, k, log =>
    let log' := log ++ recordReads f (requests f master domain trial k)
    match (trial f (seed f master domain k)).1 with
    | .error .rejected => loop fuel (k+1) log'
    | .error e => (.error e, log')
    | .ok proof => (.ok (proof,k), log')

def prefixTrial (raw : Trial R) : Trial R :=
  fun g s => (publish (raw g s).1, (raw g s).2)

/-- air.rs:542–553. A positive retry budget gives exactly one masked
attempt, including the log on both sampler and rank failure. -/
theorem terminal (fuel : ℕ) (log : Log) :
    loop f master domain (prefixTrial trial) (fuel+1) 0 log =
      ((publish (trial f master).1).map (fun v => (v,0)),
        log ++ recordReads f (trial f master).2) := by
  rw [loop]
  simp only [requests,prefixTrial,seed,ite_true,List.nil_append]
  cases (trial f master).1 with
  | ok => rfl
  | error e => cases e <;> rfl

theorem rank_abort (fuel : ℕ) (log : Log) (h : (trial f master).1 = .error .rejected) :
    loop f master domain (prefixTrial trial) (fuel+1) 0 log =
      (.error .guard, log ++ recordReads f (trial f master).2) := by
  rw [terminal,h]; rfl

theorem retry (fuel : ℕ) (log : Log) (h : (trial f master).1 = .error .rejected) :
    loop f master domain trial (fuel+1) 0 log =
      loop f master domain trial fuel 1 (log ++ recordReads f (trial f master).2) := by
  rw [loop]
  simp only [seed,requests,ite_true,List.nil_append,h]

def agrees (log : Log) := ∀ k y, (k,y) ∈ log → f k = y

theorem retained (fuel k : ℕ) (log : Log) (h : agrees f log) :
    ∃ reads, (loop f master domain trial fuel k log).2 = log ++ reads ∧
      agrees f (loop f master domain trial fuel k log).2 := by
  induction fuel generalizing k log with
  | zero => exact ⟨[],(List.append_nil _).symm,h⟩
  | succ fuel ih =>
    let delta := recordReads f (requests f master domain trial k)
    have ok : agrees f (log ++ delta) := by
      intro u y hu
      rcases List.mem_append.mp hu with hu|hu
      · exact h _ _ hu
      · obtain ⟨j,_,e⟩ := List.mem_map.mp hu
        cases e; rfl
    rw [loop]
    split
    · obtain ⟨xs,hx,ha⟩ := ih (k+1) _ ok
      exact ⟨delta ++ xs,hx.trans (List.append_assoc ..),ha⟩
    · exact ⟨delta,rfl,ok⟩
    · exact ⟨delta,rfl,ok⟩

/-- mask.rs uses a separate domain and a wrapping counter. Here none
means no return within the fuel, as distinct from a PREFIX error. -/
def maskSeed := f ("ASPIS-STARK:PROVER:MASK-SEED".toList.map Char.toNat ++ word master)

def maskWord (s : Digest) (row : Index) (i : Fin 256) :=
  f ("ASPIS-STARK:PROVER:MASK-COLUMN".toList.map Char.toNat ++ word s ++ idx row ++ [i.val])

def uniformFuel (s : Digest) (row : Index) (n : ℕ) :=
  counter decodeF n (fun i => maskWord f s row (Fin.ofNat 256 i.val))

def maskColumn (n : ℕ) (row : Index) := uniformFuel f (maskSeed f master) row n

def fromSeed (n : ℕ) :=
  ((fun b => f (encode (.branch master b))), maskColumn f master n)

theorem exhausted (n : ℕ) (v : Words n) :
    counter decodeF n v = none ↔ ∀ i, V2.ZK.draw decodeF (v i) = none := by
  induction n with
  | zero => simp [counter]
  | succ n ih =>
    rw [counter,Fin.forall_fin_succ]
    cases e : V2.ZK.draw decodeF (v 0) <;> simp [ih,Fin.tail]

/-- After 256 misses every later read is at an already rejected key. -/
theorem wrap (s : Digest) (row : Index) (miss : uniformFuel f s row 256 = none) (n : ℕ) :
    uniformFuel f s row n = none := by
  have all := (exhausted 256 _).mp miss
  apply (exhausted n _).mpr
  intro i
  let j := Fin.ofNat 256 i.val
  have e : Fin.ofNat 256 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact (show V2.ZK.draw decodeF (maskWord f s row j) = none by
    simpa only [e] using all j)

#print axioms terminal
#print axioms rank_abort
#print axioms retry
#print axioms retained
#print axioms wrap
end StarkGen.Zk.Prefix.Seeded.Control
