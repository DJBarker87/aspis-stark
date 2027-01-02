import Cost.Field

/-! Executable coefficient operations for the differential test. Addition,
subtraction and multiplication project the values from Cost.Field. -/

open V2.Sound V2.Cost
open scoped V2.Sound.Concrete
namespace StarkGen.FiatShamir.Discharge.Executable

def binary {A : Type} (op : A → A → A) (unit x : A) (n : ℕ) : A :=
  ((List.range (n.log2+1)).foldl (fun (r,a) i =>
    (if n.testBit i then op r a else r, op a a)) (unit,x)).1

-- Both products equal p+1.
#guard 4 * 536870912 == p+1 && 16 * 134217728 == p+1

scoped instance : Zero F5 := ⟨F5.zero⟩
scoped instance : One F5 := ⟨F5.one⟩
scoped instance : Add F5 := ⟨fun a b => (F5.addM a b).val⟩
scoped instance : Sub F5 := ⟨fun a b => (F5.subM a b).val⟩
scoped instance : Mul F5 := ⟨fun a b => (F5.mulM a b).val⟩
scoped instance : NatCast F5 := ⟨fun n => F5.ofM n⟩
scoped instance (n : ℕ) [n.AtLeastTwo] : OfNat F5 n := ⟨F5.ofM n⟩
scoped instance : Pow F5 ℕ := ⟨binary (· * ·) 1⟩
scoped instance : Div F5 := ⟨fun a b =>
  if b = 4 then (F5.mulMM 536870912 a).val
  else if b = 16 then (F5.mulMM 134217728 a).val
  else a * binary (· * ·) 1 b (p^5-2)⟩

scoped instance : Zero G10 := ⟨G10.zero⟩
scoped instance : One G10 := ⟨G10.one⟩
scoped instance : Add G10 := ⟨fun a b => (G10.addM a b).val⟩
scoped instance : Sub G10 := ⟨fun a b => (G10.subM a b).val⟩
scoped instance : Mul G10 := ⟨fun a b => (G10.mulM a b).val⟩
scoped instance : NatCast G10 := ⟨fun n => G10.ofM n⟩
scoped instance (n : ℕ) [n.AtLeastTwo] : OfNat G10 n := ⟨G10.ofM n⟩
scoped instance : Pow G10 ℕ := ⟨binary (· * ·) 1⟩
scoped instance : Div G10 := ⟨fun a b =>
  if b = 4 then (G10.mulMM 536870912 a).val
  else if b = 16 then (G10.mulMM 134217728 a).val
  else a * binary (· * ·) 1 b (p^10-2)⟩

end StarkGen.FiatShamir.Discharge.Executable
