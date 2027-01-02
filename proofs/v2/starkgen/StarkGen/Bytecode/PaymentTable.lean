import StarkGen.Bytecode.FrozenPairs

namespace StarkGen.Bytecode.Payment
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem public_ok : pubsOk payment_description.pubs = true := by
  have no : PubType.ext ∉ payment_description.pubs := by
    simp [payment_description]
  simp only [pubsOk,Bool.and_eq_true,List.all_eq_true]
  refine ⟨Eq.refl true, fun i _ j _ => ?_⟩
  have h : payment_description.pubs[i]? ≠ some .ext :=
    fun e => no (List.mem_of_getElem? e)
  simp [h]

def adjacent (i : ℕ) :=
  keyLt (entryKey (table.entries.getD i default)) (entryKey (table.entries.getD (i+1) default))

def chunkOk (xs : List Entry) (offset : ℕ) : Prop :=
  xs.all (entryOk payment_description table) = true ∧
  (List.range' offset (min xs.length (277-offset))).all adjacent = true

theorem tableChecks
    (e : table.entries.all (entryOk payment_description table) = true)
    (a : (List.range 277).all adjacent = true) :
    tableOk payment_description table = true ∧ pairsOk table = true := by
  refine ⟨?_,Frozen.allPairs.ok⟩
  simp only [tableOk,Bool.and_eq_true]
  refine ⟨⟨⟨?_,e⟩,a⟩,groupBound_all⟩
  repeat' constructor

theorem appendAll {α} {p : α → Bool} {xs ys}
    (x : List.all xs p = true) (y : List.all ys p = true) : (xs ++ ys).all p = true := by
  rw [List.all_append,x,y]; rfl

end StarkGen.Bytecode.Payment
