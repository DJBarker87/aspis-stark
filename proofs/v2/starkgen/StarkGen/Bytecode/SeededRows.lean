import StarkGen.Bytecode.SeededHalf

/-! Convert the sampler accumulator into columns in source order.
Retain failures on the counter tape. In the uniform game the base
digits and the three extension columns are jointly independent. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

variable {H : Type}

abbrev ColumnView (H : Type) :=
  List (Option M) → List (Option F) → PMF H

def asColumns (n : ℕ) (k : ColumnView H) (xs : List (Option F)) :=
  k ((xs.reverse.take n).map (Option.map fun y => coordinates y 0)) (xs.reverse.drop n)

def success {E : Type} {n : ℕ} (x : Fin n → E) := (List.ofFn x).map some

theorem head_bind {E : Type} [Fintype E] [Nonempty E] (n : ℕ)
    (k : (Fin (n+1) → E) → PMF H) :
    (uniformOfFintype (Fin (n+1) → E)).bind k =
    (uniformOfFintype E).bind fun y =>
      (uniformOfFintype (Fin n → E)).bind fun v => k (Fin.cons y v) := by
  rw [uniform_prod_bind (fun z : E × (Fin n → E) => k (Fin.cons z.1 z.2))]
  exact (bind_uniform_equiv (uncons n).symm k).symm

theorem segment (n t : ℕ) (k : List (Option F) → PMF H) (xs : List (Option F)) :
    rows ((uniformOfFintype F).map some) k (n+t) xs =
      (uniformOfFintype (Fin n → F)).bind fun v =>
        rows ((uniformOfFintype F).map some) k t ((success v).reverse ++ xs) := by
  induction n generalizing xs with
  | zero => simp [success,PMF.bind_const]
  | succ n ih =>
    rw [Nat.succ_add,rows,PMF.bind_map,head_bind]
    simp only [Function.comp_def,ih,success,List.ofFn_succ,List.map_cons,
      List.reverse_cons,List.append_assoc,List.singleton_append,Fin.cons_zero,Fin.cons_succ]

theorem digits_joint (n : ℕ) (k : (Fin n → M) → PMF H) :
    ((uniformOfFintype (Fin n → F)).bind fun v => k (fun i => coordinates (v i) 0)) =
      (uniformOfFintype (Fin n → M)).bind k := by
  induction n with
  | zero =>
    have eq : ∀ v : Fin 0 → F, (fun i => coordinates (v i) 0) = (fun _ => 0) :=
      fun _ => Subsingleton.elim _ _
    simp only [eq,PMF.bind_const]
    exact (PMF.bind_const (uniformOfFintype (Fin 0 → M)) (k (fun _ => 0))).symm.trans
      (congrArg _ (funext fun _ => congrArg k (Subsingleton.elim _ _)))
  | succ n ih =>
    rw [head_bind,head_bind (E := M)]
    have cons (y : F) (v : Fin n → F) :
        (fun i => coordinates ((Fin.cons y v : Fin (n+1) → F) i) 0) =
          Fin.cons (coordinates y 0) (fun i => coordinates (v i) 0) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [cons]
    refine Eq.trans ?_ (uniform_base (fun y =>
      (uniformOfFintype (Fin n → M)).bind fun v => k (Fin.cons y v)))
    apply congrArg ((uniformOfFintype F).bind)
    funext y
    exact ih (fun v => k (Fin.cons (coordinates y 0) v))

theorem column_law (n t : ℕ) (k : ColumnView H) :
    rows ((uniformOfFintype F).map some) (asColumns n k) (n+t) [] =
      (uniformOfFintype (Fin n → M)).bind fun v =>
        (uniformOfFintype (Fin t → F)).bind fun w => k (success v) (success w) := by
  rw [segment,← digits_joint]
  apply congrArg ((uniformOfFintype (Fin n → F)).bind)
  funext v
  rw [show t = t+0 from rfl,segment t 0]
  apply congrArg ((uniformOfFintype (Fin t → F)).bind)
  funext w
  have len : (success v).length = n := by simp [success]
  simp only [rows,asColumns,List.append_nil,List.reverse_append,List.reverse_reverse]
  have take : (success v ++ success w).take n = success v := by
    simpa only [len] using @List.take_left _ (success v) (success w)
  have drop : (success v ++ success w).drop n = success w := by
    simpa only [len] using @List.drop_left _ (success v) (success w)
  rw [take,drop]
  simp [success,List.map_ofFn,Function.comp_def]

#print axioms segment
#print axioms digits_joint
#print axioms column_law
end StarkGen.Zk.Prefix.Seeded
