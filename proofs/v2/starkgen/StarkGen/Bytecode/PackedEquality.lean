import StarkGen.Bytecode.PackedBlock0
import StarkGen.Bytecode.PackedBlock1
import StarkGen.Bytecode.PackedBlock2
import StarkGen.Bytecode.PackedBlock3
noncomputable section
namespace StarkGen.Bytecode.Payment.Hand
variable {E : Type} [Field E] (e : Env E)

theorem arithmetic_eq : packedLanes e = arithmetic e := by
  have cert : Segment e 167 439 packed := by
    unfold packed
    exact (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (block0 e) (block1 e)) (block2 e)) (block3 e)) (block4 e)) (block5 e)) (block6 e)) (block7 e)) (block8 e)) (block9 e)) (block10 e)) (block11 e)) (block12 e)) (block13 e)) (block14 e)) (block15 e))
  have hs : Agree e (start e) 167 := by
    intro j hj
    simp only [wire,ite_eq_left hj]
  have hm : Agree e (middle e) 439 := cert _ hs
  have hb : destinations.all (fun j => decide (j < 439)) = true := rfl
  refine (List.map_congr_left (l := destinations)
    (fun j hj => hm j (of_decide_eq_true (List.all_eq_true.mp hb _ hj)))).trans ?_
  rfl

#print axioms arithmetic_eq
end StarkGen.Bytecode.Payment.Hand
