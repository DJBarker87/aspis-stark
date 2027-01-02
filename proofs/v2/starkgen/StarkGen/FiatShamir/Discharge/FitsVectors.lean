import StarkGen.FiatShamir.Discharge.FitsInteger

/-! Executable comparison on the numeric fields used by registration.
Run fits128_ref.py --lean fits-input.txt in the compilation directory. -/
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge

private def compareRow (line : String) : Bool := Id.run do
  let some ns := (line.splitOn " ").mapM String.toNat? | return false
  let [n,base,c2,c1,opens,b,q,blocks,draws,k,attempts,degree,zk,lanes,helpers,
       links,linkDegree,x,y,z,v,u,w,j,result] := ns | return false
  let d : Description :=
    { Fibonacci.vector n b q with
      shape := ⟨n,base,c2,c1,List.replicate opens .identity,[]⟩
      protocol := ⟨b,q,blocks,draws,k,attempts,degree,4,n+2,zk == 1,base+c2,
                   5,4,[2,2],lanes,helpers,links,linkDegree⟩
      slotNodes := (x,y,z) }
  let sq := (n+b-2)*q
  return IntPrice.V d == v && IntPrice.j v == j && IntPrice.W k sq == w &&
    IntPrice.U (configOf d) v sq == u && (fits128Int d).toNat == result

#eval show IO Unit from do
  let rows ← IO.FS.lines "fits-input.txt"
  unless rows.size == 360 do throw (IO.userError "wrong vector count")
  for i in [:rows.size] do
    unless compareRow rows[i]! do throw (IO.userError s!"price mismatch at row {i}")
  IO.println s!"{rows.size} matching prices and decisions"

end StarkGen.FiatShamir.Discharge
