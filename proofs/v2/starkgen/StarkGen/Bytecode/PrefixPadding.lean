import StarkGen.Bytecode.PrefixTape

/-! An ordinary opening at an active Boolean point never uses a free cell.
The successor can reach the first padding row. -/
noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {F : Type} [Field F]
local notation "cfg" => cfgOf d

theorem free_weight (reg : Registered d) (hm : d.masked = true)
    (r s : IOP.Row cfg) (hr : padding d r = false)
    (hs : freeRow d (rowIdx s)) (i : ℕ) (hi : i < d.shape.nOpen) :
    openW (d.openingAt i) (bitPt _ (rowIdx r)) s = (0:F) :=
  unused_opening reg.1 hm ((padding_iff hm r).mp hr) hs (row_lt (dim reg.1) s) i hi

#print axioms free_weight
end StarkGen.Zk.Prefix
