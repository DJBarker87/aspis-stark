import StarkGen.Bytecode.PaymentTable

-- From the two Rust vectors by freeze.py.
namespace StarkGen.Bytecode.Payment.Frozen
open Wire
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem small0 : chunkOk entries0 0 := ⟨Eq.refl true,Eq.refl true⟩
theorem small1 : chunkOk entries1 16 := ⟨Eq.refl true,Eq.refl true⟩
theorem small2 : chunkOk entries2 32 := ⟨Eq.refl true,Eq.refl true⟩
theorem small3 : chunkOk entries3 48 := ⟨Eq.refl true,Eq.refl true⟩
theorem small4 : chunkOk entries4 64 := ⟨Eq.refl true,Eq.refl true⟩
theorem small5 : chunkOk entries5 80 := ⟨Eq.refl true,Eq.refl true⟩
theorem small6 : chunkOk entries6 96 := ⟨Eq.refl true,Eq.refl true⟩
theorem small7 : chunkOk entries7 112 := ⟨Eq.refl true,Eq.refl true⟩
theorem small8 : chunkOk entries8 128 := ⟨Eq.refl true,Eq.refl true⟩
theorem small9 : chunkOk entries9 144 := ⟨Eq.refl true,Eq.refl true⟩
theorem small10 : chunkOk entries10 160 := ⟨Eq.refl true,Eq.refl true⟩
theorem small11 : chunkOk entries11 176 := ⟨Eq.refl true,Eq.refl true⟩
theorem small12 : chunkOk entries12 192 := ⟨Eq.refl true,Eq.refl true⟩
theorem small13 : chunkOk entries13 208 := ⟨Eq.refl true,Eq.refl true⟩
theorem small14 : chunkOk entries14 224 := ⟨Eq.refl true,Eq.refl true⟩
theorem small15 : chunkOk entries15 240 := ⟨Eq.refl true,Eq.refl true⟩
theorem small16 : chunkOk entries16 256 := ⟨Eq.refl true,Eq.refl true⟩
theorem small17 : chunkOk entries17 272 := ⟨Eq.refl true,Eq.refl true⟩
theorem table_ok : tableOk payment_description table = true ∧ pairsOk table = true := by
  apply tableChecks
  · have h := (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll small0.1 small1.1) small2.1) small3.1) small4.1) small5.1) small6.1) small7.1) small8.1) small9.1) small10.1) small11.1) small12.1) small13.1) small14.1) small15.1) small16.1) small17.1)
    exact h
  · have h := (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll (appendAll small0.2 small1.2) small2.2) small3.2) small4.2) small5.2) small6.2) small7.2) small8.2) small9.2) small10.2) small11.2) small12.2) small13.2) small14.2) small15.2) small16.2) small17.2)
    exact h
#print axioms table_ok
end StarkGen.Bytecode.Payment.Frozen
