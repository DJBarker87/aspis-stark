import StarkGen.FiatShamir.Discharge.SemanticDraws
import StarkGen.FiatShamir.Discharge.FieldRows

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}
variable (v : GenLift d reg fmt e u N z l)
  (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
variable {r : ℕ} {s last : Digest} {p : Bytes}

def OpenStep (i : Fin N) (s : Digest) (r : ℕ) (p : Bytes) (last : Digest) :=
  Produced v i (absorbInput s r p) (v.offers i) ∧
  z.lookup (octets (v.offers i) ++ [2]) = some last

include ok scope

theorem open_route (hr : r < 96) (hm : openShape d r = some p.length)
    (ha : z.lookup (absorbInput s r p) = some a) :
    ∃ i, Produced v i (absorbInput s r p) (v.offers i) ∧
      v.offers i = a ∧ Located v i a true r 0 := by
  obtain ⟨i,h⟩ := produced_long v ha (by rw [absorb_length]; omega)
  exact ⟨i,⟨h.1,h.2.1,rfl⟩,h.2.2,opening_located v ok scope hr hm h⟩

theorem scalar_draw {t : F} {slot : GenSlot d reg e} (hr : r < 96)
    (hm : openShape d r = some p.length)
    (coord : genSlotAt d reg e true r [1] 0 = some slot)
    (h : scalarF (fun x => z.lookup x) s r p = some (t,last)) :
    ∃ i, OpenStep v i s r p last ∧ ordinarySampleF (bundleAt v i slot) = t := by
  obtain ⟨a,b,ha,hb,hn,ht⟩ := scalar_row h
  obtain ⟨i,f,he,loc⟩ := open_route v ok scope hr hm ha
  rw [located_digest v ok scope loc coord hb (Nat.zero_le _)] at ht
  exact ⟨i,⟨f,by rw [he]; exact hn⟩,ht.symm⟩

theorem extension_draw {t : G} {lo hi : GenSlot d reg e} (hr : r < 96)
    (hm : openShape d r = some p.length)
    (cl : genSlotAt d reg e true r [1,0] 0 = some lo)
    (ch : genSlotAt d reg e true r [1,1] 0 = some hi)
    (h : scalarG (fun x => z.lookup x) s r p = some (t,last)) :
    ∃ i, OpenStep v i s r p last ∧
      ordinarySampleG (bundleAt v i lo) (bundleAt v i hi) = t := by
  obtain ⟨a,b,c,ha,hb,hc,hn,ht⟩ := extension_row h
  obtain ⟨i,f,he,loc⟩ := open_route v ok scope hr hm ha
  rw [located_digest v ok scope loc cl hb (Nat.zero_le _),
    located_digest v ok scope loc ch hc (Nat.zero_le _)] at ht
  exact ⟨i,⟨f,by rw [he]; exact hn⟩,ht.symm⟩

theorem affine_draw {g : List G} (pos : 0 < (cfgOf d).cols)
    (hm : openShape d 30 = some p.length)
    (h : sampleAffineG (fun x => z.lookup x) s 30 p (cfgOf d).cols = some (g,last)) :
    ∃ i, OpenStep v i s 30 p last ∧ g.length = (cfgOf d).cols ∧ g.getD 0 0 = 1 ∧
      ∀ k : Fin ((cfgOf d).cols-1),
        ordinarySampleG
          (bundleAt v i ⟨.affineBatch,⟨2*k.val,by change _ < 2*((cfgOf d).cols-1); omega⟩,(0 : Fin 1)⟩)
          (bundleAt v i ⟨.affineBatch,⟨2*k.val+1,by change _ < 2*((cfgOf d).cols-1); omega⟩,(0 : Fin 1)⟩)
          = g.getD (k.val+1) 0 := by
  obtain ⟨len,h0,a,ha,hn,draw⟩ := affine_row pos h
  obtain ⟨i,f,he,loc⟩ := open_route v ok scope (by decide) hm ha
  refine ⟨i,⟨f,by rw [he]; exact hn⟩,len,h0,?_⟩
  intro k
  obtain ⟨b,c,hb,hc,ht⟩ := draw k
  rw [located_digest v ok scope loc (affine_slot k 0) hb (Nat.zero_le _),
    located_digest v ok scope loc (affine_slot k 1) hc (Nat.zero_le _)] at ht
  exact ht.symm

theorem final_draw {t : F} (k : Fin (d.shape.n-4)) (len : p.length = 80)
    (h : scalarF (fun x => z.lookup x) s (50+k.val) p = some (t,last)) :
    ∃ i, OpenStep v i s (50+k.val) p last ∧
      ordinarySampleF (bundleAt v i ⟨.finalRounds,k,(0 : Fin 1)⟩) = t := by
  have hv := reg.1
  simp only [validOk,shapeOk,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hm : openShape d (50+k.val) = some p.length := by
    delta openShape
    rw [ite_eq_left (show 50 ≤ 50+k.val ∧ 50+k.val < 50+(d.shape.n-4) by omega),len]
  exact scalar_draw v ok scope (by omega) hm (final_slot k) h

#print axioms open_route
#print axioms scalar_draw
#print axioms extension_draw
#print axioms affine_draw
#print axioms final_draw
end StarkGen.FiatShamir.Discharge.Rust
