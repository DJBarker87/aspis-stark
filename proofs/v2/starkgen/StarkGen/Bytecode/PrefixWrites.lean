import StarkGen.Bytecode.PrefixOrder
import StarkGen.Bytecode.PrefixBatch

noncomputable section
namespace StarkGen.Zk.Prefix
open Bytecode Finset
open scoped Classical
variable {d : Description} {F : Type} [Field F]
local notation "cfg" => cfgOf d

theorem prefix_limits (reg : Registered d) (hm : d.masked = true) :
    prefixOk d = true := by
  have fmt : formatOk d = true := by
    have hv := reg.1
    simp only [validOk,Bool.and_eq_true] at hv
    tauto
  simp only [formatOk,Bool.and_eq_true,hm,Bool.not_true,Bool.false_or] at fmt
  exact fmt.2

theorem reserved (reg : Registered d) (hm : d.masked = true) :
    (cfg).base + 3 ≤ (cfg).cols ∧ d.protocol.maskCol + 1 = (cfg).cols ∧
    (cfg).n * ((cfg).dR+1) ≤ 2^(cfg).n := by
  have h := prefix_limits reg hm
  simp only [prefixOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Shape.nCols] at h
  change d.shape.nBase + 3 ≤ d.shape.nBase + d.shape.nC2 + d.shape.nC1 ∧
    d.protocol.maskCol + 1 = d.shape.nBase + d.shape.nC2 + d.shape.nC1 ∧
    d.shape.n * (d.protocol.sumcheckDegree+1) ≤ 2^d.shape.n
  omega

def order (reg : Registered d) : Fin (2^(cfg).n) ≃ IOP.Row cfg :=
  Equiv.ofBijective _ (coefficient_permutation reg)

def start (c : Config) := 2^c.n - c.n*(c.dR+1)

theorem position (reg : Registered d) (hm : d.masked = true)
    (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :
    ((order reg).symm (maskIndex d i j)).val =
      start cfg + i.val * ((cfg).dR+1) + j.val := by
  have h := (reserved reg hm).2.2
  have le := Nat.mul_le_mul_right ((cfg).dR+1) i.isLt
  rw [Nat.succ_mul] at le
  let k : Fin (2^(cfg).n) :=
    ⟨start cfg + i.val * ((cfg).dR+1) + j.val,by unfold start; omega⟩
  exact congrArg Fin.val ((order reg).symm_apply_apply k)

def writeSpare (reg : Registered d) : Spare cfg F →ₗ[F] Column cfg F where
  toFun s r := let k := ((order reg).symm r).val
               if h : k < start cfg then s ⟨k,h⟩ else 0
  map_add' := by intros; funext r; dsimp; split <;> simp
  map_smul' := by intros; funext r; dsimp; split <;> simp

def writeMask (reg : Registered d) (m : Mask cfg F) (r : IOP.Row cfg) : F :=
  let k := ((order reg).symm r).val
  let i := (k - start cfg) / ((cfg).dR+1)
  let j := (k - start cfg) % ((cfg).dR+1)
  if h : start cfg ≤ k ∧ i < (cfg).n then
    Fin.cases (m.1 ⟨i,h.2⟩) (m.2 ⟨i,h.2⟩) (⟨j,Nat.mod_lt _ (by omega)⟩ : Fin ((cfg).dR+1))
  else 0

theorem mask_write (reg : Registered d) (hm : d.masked = true) (m : Mask cfg F)
    (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :
    writeMask reg m (maskIndex d i j) = Fin.cases (m.1 i) (m.2 i) j := by
  have hj := j.isLt
  have he : start cfg + i.val * ((cfg).dR+1) + j.val - start cfg =
      j.val + ((cfg).dR+1) * i.val := by rw [Nat.mul_comm]; omega
  simp only [writeMask,position reg hm,he,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
    dite_eq_left (And.intro (by omega : start cfg ≤ start cfg + i.val * ((cfg).dR+1) + j.val) i.isLt)]

theorem spare_zero (reg : Registered d) (hm : d.masked = true)
    (s : Spare cfg F) (i : Fin (cfg).n) (j : Fin ((cfg).dR+1)) :
    writeSpare reg s (maskIndex d i j) = 0 := by
  simp only [writeSpare,LinearMap.coe_mk,AddHom.coe_mk,position reg hm]
  split <;> first | omega | rfl

#print axioms reserved
#print axioms position
#print axioms mask_write
#print axioms spare_zero
end StarkGen.Zk.Prefix
