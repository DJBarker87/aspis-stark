import StarkGen.Bytecode.PaymentV2

namespace StarkGen.Bytecode.Payment

/-- Compute candidate certificates. Only Cert.certify consumes the hints. -/
def hints (d : Description) : IO Unit := do
  let mut w := Walk.init
  for i in d.code do
    let ws := writes i
    let n := walkStep d w i
    let vals := ws.map fun r => (List.range 10).map (n.deg r)
    let clean := match i with
      | .ldcol .. | .ldcols .. | .ldchs .. | .ldch .. | .selprod .. | .selsum .. | .logup .. => false
      | _ => (ws.headD 0) < 446
    IO.println s!"hint {ws.headD 0} {clean} {vals}"
    w := {n with deg := fun r j => match ws.findIdx? (· == r) with
      | some g => (vals.getD g []).getD j 0
      | none => w.deg r j}
  IO.println s!"counts {w.ok} {w.nEmit} {w.nSum} {w.helpers} {(List.range 10).map w.cdeg} {(List.range 10).map w.sdeg}"

#eval hints payment_description
#eval hints paymentV2

end StarkGen.Bytecode.Payment
