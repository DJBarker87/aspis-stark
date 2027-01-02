import StarkGen.Bytecode.SeededComparison

/-! Short circuit the list of cell draws at the first exhaustion.
Only the cell reads are listed here. Hashes between writes belong
to the transcript program. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

def collect {A : Type} : List (Option A) → Option (List A)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (collect xs).map (List.cons x)

def untilMiss (f : Oracle) : List (List Bytes) → List Bytes × Option (List F)
  | [] => ([],some [])
  | ks :: rest =>
    let y := scan ks f
    match y.2 with
    | none => (y.1,none)
    | some v =>
      let z := untilMiss f rest
      (y.1 ++ z.1, z.2.map (List.cons v))

theorem first_stop (f : Oracle) (ks : List (List Bytes)) :
    (untilMiss f ks).2 = collect (ks.map fun k => (scan k f).2) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases e : (scan k f).2 <;> simp only [untilMiss,e,List.map_cons,collect,ih]

theorem in_order (n : ℕ) (w : Private n) (xs : List (Option F)) :
    (consume decodeF n w xs).reverse =
      xs.reverse ++ List.ofFn (fun i => counter decodeF 256 (w i)) := by
  induction n generalizing xs with
  | zero => simp [consume]
  | succ n ih =>
    rw [consume,ih,List.ofFn_succ]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,Fin.tail]

variable {d : Description} {b l q : ℕ} {S H : Type}
    (nc : cells d = number b) (hb : b ≤ 253) (hl : l ≤ 2^32)
    (ops : Calls (slots b l)) (init : Words (slots b l) → S)

def keysInOrder (master : Digest) :=
  List.ofFn fun i : Fin (cells d) => List.ofFn fun t : Fin 256 =>
    encode (.cell master (location hb (Fin.cast nc i)) t)

def checked (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q)
    (x : Stream Rest) (a : List (Option M)) (e : List (Option F)) :=
  match collect a, collect e with
  | some v, some u => ok x v u
  | _, _ => guard

variable (guard : Seen S H (labels l) q)
    (ok : Stream Rest → List M → List F → Seen S H (labels l) q)

def select (n : ℕ) (x : Stream Rest) : Option (List F) → Seen S H (labels l) q
  | none => guard
  | some vs => ok x ((vs.take n).map fun y => coordinates y 0) (vs.drop n)

theorem split_cells (n : ℕ) (x : Stream Rest) (xs : List (Option F)) :
    checked guard ok x ((xs.take n).map (Option.map fun y => coordinates y 0)) (xs.drop n) =
      select guard ok n x (collect xs) := by
  have split (a e : List (Option F)) :
      collect (a ++ e) = (collect a).bind fun v => (collect e).map (v ++ ·) := by
    induction a with
    | nil => simp [collect]
    | cons y a ih =>
      cases y <;> simp only [List.cons_append,collect,ih]
      all_goals cases collect a <;> cases collect e <;> rfl
  have digit (a : List (Option F)) :
      collect (a.map (Option.map fun y => coordinates y 0)) =
        (collect a).map (List.map fun y => coordinates y 0) := by
    induction a with
    | nil => rfl
    | cons y a ih =>
      cases y <;> simp only [List.map_cons,Option.map,collect,ih]
      cases collect a <;> rfl
  have all : collect xs =
      (collect (xs.take n)).bind fun v => (collect (xs.drop n)).map (v ++ ·) := by
    rw [← split,List.take_append_drop]
  have len (ys : List (Option F)) (v : List F) (h : collect ys = some v) :
      v.length = ys.length := by
    induction ys generalizing v with
    | nil => cases h; rfl
    | cons y ys ih =>
      cases y with
      | none => contradiction
      | some y =>
        obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp h
        exact congrArg Nat.succ (ih t e)
  rw [checked,digit,all]
  cases ha : collect (xs.take n) with
  | none => rfl
  | some v =>
    cases he : collect (xs.drop n) with
    | none => rfl
    | some u =>
      have hv := len _ _ ha
      have hu := len _ _ he
      simp only [List.length_take,List.length_drop] at hv hu
      by_cases h : n ≤ xs.length
      · have hv' : v.length = n := hv.trans (min_eq_left h)
        simp only [Option.map,Option.bind,select,← hv',List.take_left,List.drop_left]
      · have eu : u = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [Option.map,Option.bind,select,eu,List.append_nil,
          List.take_of_length_le (show v.length ≤ n by omega),
          List.drop_eq_nil_of_le (show v.length ≤ n by omega)]

theorem session_stop (v : Words (4+slots b l)) (f : Oracle) :
    let r := attempt nc ops init (checked guard ok)
    let c := program (b*511) r
    let z := runDirect c.toProgram f (supply (padded hb hl) v f) (slots b l)
    session c z = select guard ok (b*511) (r.split z).1.2
      (untilMiss f (keysInOrder nc hb (v (seedPin 0)))).2 := by
  intro r c z
  let p := (r.split z).1
  have cells_eq : (consume decodeF (cells d) p.1 []).reverse =
      (keysInOrder nc hb (v (seedPin 0))).map (fun k => (scan k f).2) := by
    rw [in_order,keysInOrder,List.map_ofFn,List.reverse_nil,List.nil_append]
    apply congrArg List.ofFn
    funext i
    exact attempt_cells nc ops init (checked guard ok) hb hl v f i
  rw [first_stop,← cells_eq]
  exact split_cells guard ok _ _ _

#print axioms first_stop
#print axioms in_order
#print axioms split_cells
#print axioms session_stop
end StarkGen.Zk.Prefix.Seeded
