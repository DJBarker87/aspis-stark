import StarkGen.Bytecode.SeededFoldRows
import StarkGen.Bytecode.SeededPublication

/-! Only the four channels at the indicated fibre enter its hash. A folded opening depends on the quotient by four. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete
set_option synthInstance.maxSize 1024

namespace SourceModel
namespace Variable
open Layouts Future.Format
variable {d : Description}
local notation "cfg" => cfgOf d


namespace Parts
open Tapes
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x y : X d) {k : ℕ}

def chan (d : Description) (i : Fin (cfgOf d).q) (s : Fin 4) :
    Fin (4*(cfgOf d).q) := ⟨4*i.val+s.val,by omega⟩

theorem fibre_eq (reg : Registered d) (a b : Draw cfg M F)
    (i j : Fin (cfg).q) (same : a.node i = b.node j) (r : IOP.Row cfg) (s : Fin 4) :
    fibreWeight reg a (chan d i s) r = fibreWeight reg b (chan d j s) r := by
  unfold fibreWeight
  have e (u : Fin (cfg).q) : (⟨(chan d u s).val/4,by unfold chan; dsimp; omega⟩ : Fin (cfg).q) = u :=
    Fin.ext (by dsimp [chan]; omega)
  have mod4 (u : Fin (cfg).q) : (chan d u s).val%4 = s.val := by dsimp [chan]; omega
  rw [e,e,mod4,mod4,same]

theorem inverse_eq {L : Type} [Field L] (emb : M → L)
    (p q : Fin (cfg).q → ℕ) (u t : Fibres cfg L)
    (i j : Fin (cfg).q) (same : p i = q j)
    (h : ∀ s, u (chan d i s) = t (chan d j s)) (s : Fin 4) :
    inverse (d := d) emb p u (chan d i s) = inverse (d := d) emb q t (chan d j s) := by
  have read (r : ℕ) (hr : r < 4) :
      extendAt u (4*i.val+r) = extendAt t (4*j.val+r) := by
    rw [extendAt,extendAt,dite_eq_left (by omega),dite_eq_left (by omega)]
    exact h ⟨r,hr⟩
  have mod4 (u : Fin (cfg).q) : (chan d u s).val%4 = s.val := by dsimp [chan]; omega
  have div4 (u : Fin (cfg).q) : (chan d u s).val/4 = u.val := by dsimp [chan]; omega
  simp only [inverse,div4,mod4,same,read 0 (by decide),read 1 (by decide),
    read 2 (by decide),read 3 (by decide)]

def atF (a : Draw cfg M F) (q : Fin (cfg).q → ℕ) (u : Column cfg F) :=
  inverse (d := d) (algebraMap M F) q ((observations c.reg a u).1.2)
def atM (a : Draw cfg M F) (q : Fin (cfg).q → ℕ) (u : Column cfg M) :=
  inverse (d := d) id q ((baseObservations c.reg a u).1.2)

theorem leaf_values (i : Fin (cfg).q) (tree : Tree) (ht : tree ≠ 2)
    (e : tree = 1 → pre decodeF x = pre decodeF y) :
    let z : Fin (cfg).q := ⟨0,(sizes c.reg).2.2.2.2⟩
    let u := indices y i
    leafBytes (make c w x v [u] (fun _ => u)) tree z = leafBytes (produce c w y v) tree i := by
  intro z u
  let p := fun _ : Fin (cfg).q => u
  let a := sampleAt x [u]
  let b := sample y
  have nodeEq : a.node z = b.node i := rfl
  have ef (t : Column cfg F) (s : Fin 4) :
      atF c a p t (chan d z s) = atF c b (indices y) t (chan d i s) := by
    refine inverse_eq (d := d) _ p (indices y) _ _ z i rfl ?_ s
    intro r
    simp only [observations,LinearMap.coe_mk,AddHom.coe_mk,fibre_eq c.reg a b z i nodeEq]
  have em (t : Column cfg M) (s : Fin 4) :
      atM c a p t (chan d z s) = atM c b (indices y) t (chan d i s) := by
    refine inverse_eq (d := d) _ p (indices y) _ _ z i rfl ?_ s
    intro r
    simp only [baseObservations,LinearMap.coe_mk,AddHom.coe_mk,fibre_eq c.reg a b z i nodeEq]
  rw [make_eq,produced]
  unfold leafBytes
  apply flatEq
  intro s _
  dsimp only
  split
  · apply congrArg₂ (· ++ ·)
    · apply flatEq
      intro j _
      exact congrArg putM (em ((data c w v (pre decodeF x)).1 j) s)
    exact congrArg putF (ef (mask c v) s)
  split
  next h =>
    apply flatEq
    intro j _
    apply congrArg putF
    unfold SourceModel.ext
    split
    next hj =>
      have aux := ef ((data c w v (pre decodeF x)).2 ⟨j,hj⟩) s
      exact aux.trans (congrArg (fun t => atF c b (indices y) ((data c w v t).2 ⟨j,hj⟩)
        (chan d i s)) (e h))
    split
    · exact ef (basis c v).2.1 s
    split
    · exact ef (basis c v).2.2 s
    · exact ef (mask c v) s
  have tr : tree = 0 ∨ tree = 1 ∨ tree = 2 := by fin_cases tree <;> decide
  rcases tr with tr|tr|tr <;> contradiction

theorem leaf_folded (a : Same x y k) (h : mid d ≤ k) (i : Fin (cfg).q) :
    leafAt c w x v 2 (indices y i/4) = leafBytes (produce c w y v) 2 i := by
  have m : mid d = kappaAt d+5 := rfl
  have e := (first_fold c w v x y a (by omega)).1
  dsimp only [leafAt,ite_true]
  rw [make_eq,produced]
  let enc := fun g : Fin 4 → Pair => (List.finRange 4).flatMap (fun s => putG (g s))
  change enc (opened d (v1 c w v x) (4*(indices y i/4))) = enc (opened d (v1 c w v y) (indices y i))
  rw [e,shared_leaf (d := d) _ _ (indices y i) (by omega)]

theorem leaf_agree (t : Tree) (e : t = 1 → pre decodeF x = pre decodeF y)
    (h : t = 2 → Same x y (mid d)) (i : Fin (cfg).q) :
    leafAt c w x v t (queried y t i) = leafBytes (produce c w y v) t i := by
  by_cases ht : t = 2
  · subst t; exact leaf_folded c w v x y (h rfl) le_rfl i
  simp only [leafAt,queried,ite_eq_right ht]
  exact leaf_values c w v x y i t ht e

#print axioms leaf_agree
end Parts

end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
