import StarkGen.Bytecode.FrozenTable
import StarkGen.Bytecode.WalkV1_tail
import StarkGen.Bytecode.WalkV2_tail
import StarkGen.Bytecode.PaymentNumerics

namespace StarkGen.Bytecode.Payment
open Frozen
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

local notation "pay" => payment_description

theorem format_v2 : formatOk paymentV2 = true := by
  have agree : paymentV2.schedule = paymentV2.tables.map compileRuns := rfl
  unfold formatOk
  rw [decide_eq_true agree]
  exact Eq.refl true

theorem poseidon_ok : poseidonOk (some params) = true := by
  simp only [poseidonOk,Bool.and_eq_true]
  exact ⟨⟨Eq.refl true,Eq.refl true⟩,Eq.refl true⟩

theorem sets_ok : sets.all (rowSetOk 10) = true := by
  change (rowSetOk 10 (sets.getD 0 default) && true) = true
  simp only [rowSetOk,Bool.and_eq_true]
  repeat' constructor

theorem shape_checks (d : Description) (f : formatOk d = true)
    (s : d.shape = shape) (p : d.protocol = proto)
    (a : d.pubs = payment_description.pubs) (b : d.consts = pool) (g : d.poseidon = some params)
    (rs : d.rowSets = sets) (ts : d.tables = [table]) (t : tableOk d table = true)
    (nr : d.nRegs = 452) (len : 1 ≤ d.code.length ∧ d.code.length ≤ 8192)
    (u : Cert.State) (h : Cert.Covers d Cert.start d.code u)
    (ok : u.w.ok = true) (em : u.w.nEmit = 33) (sm : u.w.nSum = 1) (he : u.w.helpers = 4)
    (deg : ((List.range 10).map fun j => max (u.w.cdeg j + 1) (u.w.sdeg j) + gateDegree d j).foldl max 0 = 27)
    (prov : u.p.ok = true) (nl : u.p.nLogup = 1)
    (out : u.p.emitted 0 = true ∧ u.p.emitted 1 = true)
    (num : (configOf d).withM31.ok128 = true) : Registered d := by
  obtain ⟨hw,hp,_⟩ := Cert.result h
  have degree : degreeBound d = 27 := by
    unfold degreeBound; rw [hw,s]; exact deg
  have l : linksCount d = 139 := by rw [linksCount,ts]; rfl
  have ld : linkDegreeCount d = 24 := by rw [linkDegreeCount,ts]; rfl
  refine ⟨?_,?_,num⟩
  · simp only [validOk, f,s,p,a,b,g,rs,ts,nr,hw,ok,em,sm,he,degree,l,ld,
      sets_ok,public_ok,poseidon_ok,List.all_cons,List.all_nil,t,decide_eq_true len.1,
      decide_eq_true len.2,Bool.and_eq_true]
    repeat' constructor
  · simp only [scopeOk,hp,p,s,ts,prov,nl,out.1,out.2,List.all_cons,List.all_nil,
      table_ok.2,Bool.and_eq_true]
    repeat' constructor

theorem registered_v1 : Registered pay :=
  shape_checks pay (Eq.refl true) rfl rfl rfl rfl rfl rfl rfl table_ok.1 rfl
    ⟨by change 1 ≤ 295; omega,by change 295 ≤ 8192; omega⟩ W1.s295 W1.certified
    rfl rfl rfl rfl (Eq.refl 27) (Eq.refl true) rfl ⟨rfl,rfl⟩ payment_ok128

theorem registered_v2 : Registered paymentV2 :=
  shape_checks paymentV2 format_v2 rfl rfl rfl rfl rfl rfl rfl table_ok.1 rfl
    ⟨by change 1 ≤ 294; omega,by change 294 ≤ 8192; omega⟩ W2.s294 W2.certified
    rfl rfl rfl rfl (Eq.refl 27) (Eq.refl true) rfl ⟨rfl,rfl⟩ payment_ok128

theorem scope_v1 : Scope pay := by
  obtain ⟨hw,_,hs⟩ := Cert.result W1.certified
  unfold Scope s8 s9 tailOk s10 s11
  rw [hw,hs]
  exact ⟨Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true⟩

theorem scope_v2 : Scope paymentV2 := by
  obtain ⟨hw,_,hs⟩ := Cert.result W2.certified
  unfold Scope s8 s9 tailOk s10 s11
  rw [hw,hs]
  exact ⟨Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true,Eq.refl true⟩

#print axioms registered_v1
#print axioms registered_v2
#print axioms scope_v1
#print axioms scope_v2
end StarkGen.Bytecode.Payment
