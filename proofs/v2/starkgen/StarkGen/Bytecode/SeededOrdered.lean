import StarkGen.Bytecode.SeededAddresses
import StarkGen.Bytecode.SeededBound

/-! The same physical clock works with arbitrary free-row counts.
The private address enumeration and the renderer use the same indices. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix)
open scoped Classical V2.Sound.Concrete

set_option synthInstance.maxSize 1024
namespace Layouts
variable {d : Description} {l a q : ℕ} {K I H S : Type} [Field K]
local notation "cfg" => cfgOf d

def group (c : ℕ) : Words (c*256) ≃ Private c where
  toFun w i t := w (finProdFinEquiv (i,t))
  invFun v j := v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv w := by funext j; simp only [Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv v := by funext i t; simp

def split (d : Description) (l : ℕ) :
    Words (Clock.width (cells d) l) ≃ Blocks d Rest × Words (labels l) :=
  let c := cells d
  let eq : Clock.width c l = c*256 + labels l + 512 := by unfold Clock.width labels; omega
  let cast : Words (Clock.width c l) ≃ Words (c*256 + labels l + 512) :=
    Equiv.arrowCongr (finCongr eq) (Equiv.refl _)
  let reorder : ((Private c × Words (labels l)) × Stream Rest) ≃
      Blocks d Rest × Words (labels l) :=
    ⟨fun x => ((x.1.1,x.2),x.1.2),fun y => ((y.1.1,y.2),y.1.2),fun _ => rfl,fun _ => rfl⟩
  (Clock.linear c l).trans (cast.trans ((Slots.cut _ _).trans ((Equiv.prodCongr
    ((Slots.cut _ _).trans (Equiv.prodCongr (group c) (Equiv.refl _))) (Slots.stream 508)).trans reorder)))

variable (reg : Registered d) (hm : d.masked = true)
  (small : (cfgOf d).cols ≤ 256) (dim : 4 ≤ (cfgOf d).n)
  (rows : 2^(cfgOf d).n ≤ 2^32) (hl : l ≤ 2^32)
local notation "m" => Clock.width (cells d) l
local notation "ix" => ordered reg hm dim rows
local notation "s" => writes reg hm small dim rows hl (6*l+1024)

theorem reserved_slots (ops : Clock.Code m) :
    Shared.reserved s (Clock.run (cells d) l ops) := by
  intro i y j e
  change (if i.val < cells d*256 + 3*l then none else _) = some j at e
  split at e
  · contradiction
  next h =>
    have low : ¬i.val < cells d*256 := fun e => h (lt_of_lt_of_le e (Nat.le_add_right _ _))
    simp only [writes,schedule,dite_eq_right low,dite_eq_right h]

theorem counter_word (ops : Clock.Code m) (v : Words (4+m)) (f : Oracle)
    (i : Fin (cells d)) (t : Fin 256) :
    let y := runDirect (Clock.run (cells d) l ops) f (supply s v f) m
    ((split d l y).1.1 i t) =
      cellAt f (v (seedPin 0)) (address reg hm small dim rows (positions reg hm ix i)) t := by
  intro y
  let u : Fin (cells d*256) := finProdFinEquiv (i,t)
  let j : Fin m := ⟨u.val,by unfold Clock.width; omega⟩
  have lo : j.val < cells d*256 := u.isLt
  have hi : j.val < cells d*256+3*l := lt_of_lt_of_le lo (Nat.le_add_right _ _)
  have eq : u.val = t.val + 256*i.val := rfl
  have p : (⟨j.val/256, by omega⟩ : Fin (cells d)) = i := Fin.ext (by dsimp [j]; omega)
  have k : (⟨j.val%256, by omega⟩ : Fin 256) = t := Fin.ext (by dsimp [j]; omega)
  have project (z : Words m) : (split d l z).1.1 i t = z j :=
    Clock.fixed (b := cells d) (l := l) z j hi
  rw [project]
  unfold y
  rw [Clock.untouched (Clock.run (cells d) l ops) _ _ j (fun _ => ite_eq_left hi) _ j.isLt le_rfl]
  simp only [supply,writes,schedule,dite_eq_left lo,p,k]
  rfl

local instance : DecidableEq Bytes := fun a j => Classical.propDecidable (a = j)

theorem table_bound [Fintype H] (sc : Scope d)
    (input : ℕ → F) (bit : ℕ → Bool) (ξ : F) (D : IOP.Geometry cfg I M F K)
    (w : IOP.Witness cfg M)
    (hw : IOP.Valid cfg (relOf d input bit ξ D (verifierZk d)) w)
    (h : Lazy.History Bytes radix a) (ops : Clock.Code m)
    (stop : Replay.View S H (labels l) m q)
    (render : Renderer d Rest S H (labels l) m q) (read : Stream Rest → Option (Frame d))
    (R : Finset Bytes) (start : H) :
    let build := display ix reg input bit ξ D (checkedPlan reg sc hm) w h render read stop
    let g := Clock.run (cells d) l ops
    let c := program (NB d) (attempt build g (split d l))
    ∀ (_first : Shared.covered R (batch s).toProgram)
      (_second : Shared.covered R g)
      (_checks : ∀ u, Replay.Checks g (split d l) (view build) u),
    Close ((uniformOfFintype (Shared.Table R)).bind fun t =>
      let f := Shared.complete R (Lazy.initial h) t
      experiment fun v => Shared.observe c (Shared.once s c.toProgram f v) f)
      ((uniformOfFintype (Shared.Table R)).bind fun t =>
        Source.simulateStep (publicBlocks decodeF read (finish (Shared.history R h t) render))
          reg input bit ξ)
      (loss d (4+m) 4 (m+q) (labels l) m a q orderF) := by
  intro build g c first second checks
  erw [Shared.averaged R h s c first second (reserved_slots reg hm small dim rows hl ops)]
  have step (t : Shared.Table R) :
      Close (joint (Shared.history R h t) c s)
        (Source.simulateStep (publicBlocks decodeF read (finish (Shared.history R h t) render))
          reg input bit ξ)
        (loss d (4+m) 4 (m+q) (labels l) m a q orderF) := by
    let ht := Shared.history R h t
    have eq := campaign_bound ix reg hm input bit ξ D (split d l) sc
      (fun _ => w) (fun _ => hw) (fun _ => ht) s (fun _ => g)
      (fun _ => read) (fun _ => render) (fun _ => stop) 1 start (fun _ => checks)
    simp only [campaign,PMF.bind_pure,Nat.cast_one,one_mul] at eq
    exact eq
  have bound := mixture (uniformOfFintype (Shared.Table R)) _ _ _ step
  rw [avg,← Finset.sum_mul,mass,one_mul] at bound
  exact bound

#print axioms table_bound
#print axioms split
#print axioms reserved_slots
#print axioms counter_word
end Layouts
end StarkGen.Zk.Prefix.Seeded
