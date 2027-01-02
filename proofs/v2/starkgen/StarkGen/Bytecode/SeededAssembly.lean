import StarkGen.Bytecode.SeededComponents

/-! Separate the dependence of the ordinary columns, batch and sumcheck messages on the public draws. -/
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
open Tapes Arrays
variable {I K : Type} [Field K] (c : Context d I K) (w : IOP.Witness (cfgOf d) M)
    (v : Input d) (x : X d)

set_option maxHeartbeats 65000 in
theorem make_eq (qs : List ℕ) (query : Fin (cfg).q → ℕ) :
    make c w x v qs query = assemble c w v x qs query := by
  dsimp only [make]
  rw [helper_eq c (challenges x)]
  dsimp only [assemble,rounds,data,batchAt,mask,basis,ordinary,proverOf,
    challenges,write,Tape.maskCol,tape,Arrays.pack]
  unfold constraintAt
  rfl

theorem produced : produce c w x v =
    assemble c w v x (scanQueries d (blocks x)).accepted (indices x) :=
  make_eq c w v x _ _

set_option maxHeartbeats 60000 in
theorem batch_eq {y : X d} {k : ℕ} (a : Same x y k) (h : kappaAt d ≤ k) :
    batchAt c w v (blocks x) (pre decodeF x) = batchAt c w v (blocks y) (pre decodeF y) := by
  have col := (Prefix.reserved c.reg c.hm).1
  have hb (i : Bases cfg) := a.weights h i.val (by have := i.isLt; omega)
  have he (i : Helpers cfg) := a.weights h ((cfg).base+i.val) (by have := i.isLt; omega)
  have hm := a.weights h ((cfg).cols-1) (by omega)
  have hu := a.weights h ((cfg).cols-3) (by omega)
  have hv := a.weights h ((cfg).cols-2) (by omega)
  simp only [batchAt,rawBatch,a.1,hb,he,hm,hu,hv]

#print axioms produced
end Parts
end Variable
end SourceModel
end StarkGen.Zk.Prefix.Seeded
