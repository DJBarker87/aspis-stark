import StarkGen.Bytecode.WalkCertificate
import StarkGen.Bytecode.PaymentData

-- make_fixtures.py from preimage, SHA-256 fd6f9e7e62f301a7deabb0557b4a49f7a861b838f469fc4584724b98c5e83289
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge.Fixtures.Preimage
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op1 : Instr := .rowsel 2 11
def op2 : Instr := .rowsel 3 0
def op3 : Instr := .ldcols 4 0 24 0
def op4 : Instr := .ldcols 28 0 24 0
def op5 : Instr := .ldcols 52 0 24 1
def op6 : Instr := .ldcols 76 24 3 0
def op7 : Instr := .selprod 79 6 4
def op8 : Instr := .selprod 95 2 1
def op9 : Instr := .selprod 97 1 1
def op10 : Instr := .mul 95 95 97
def op11 : Instr := .selprod 96 0 1
def op12 : Instr := .mul 95 95 96
def op13 : Instr := .pos2 96 28 52 28 76 95 79 0
def op14 : Instr := .emit 96
def op15 : Instr := .emit 97
def op16 : Instr := .emit 98
def op17 : Instr := .emit 99
def op18 : Instr := .emit 100
def op19 : Instr := .emit 101
def op20 : Instr := .emit 102
def op21 : Instr := .ldpub 28 0
def op22 : Instr := .sub 28 4 28
def op23 : Instr := .ldpub 29 1
def op24 : Instr := .sub 29 5 29
def op25 : Instr := .ldpub 30 2
def op26 : Instr := .sub 30 6 30
def op27 : Instr := .ldpub 31 3
def op28 : Instr := .sub 31 7 31
def op29 : Instr := .pma 28 0 2 28 29 30 31
def op30 : Instr := .pma 28 28 3 14 15 16 17
def op31 : Instr := .emit 28
def op32 : Instr := .ldpub 28 4
def op33 : Instr := .sub 28 8 28
def op34 : Instr := .ldpub 29 5
def op35 : Instr := .sub 29 9 29
def op36 : Instr := .ldpub 30 6
def op37 : Instr := .sub 30 10 30
def op38 : Instr := .ldpub 31 7
def op39 : Instr := .sub 31 11 31
def op40 : Instr := .pma 28 0 2 28 29 30 31
def op41 : Instr := .addc 29 18 799914678
def op42 : Instr := .addc 30 19 2147483637
def op43 : Instr := .pma 28 28 3 29 30 20 21
def op44 : Instr := .emit 28
def op45 : Instr := .ldpub 28 8
def op46 : Instr := .sub 28 12 28
def op47 : Instr := .ldpub 29 9
def op48 : Instr := .sub 29 13 29
def op49 : Instr := .pma 2 0 2 28 29 0 0
def op50 : Instr := .pma 2 2 3 22 23 24 25
def op51 : Instr := .emit 2
def op52 : Instr := .pma 2 0 3 26 27 0 0
def op53 : Instr := .emit 2

def d : Description where
  poseidon := some Payment.params
  shape := { n := 10, nBase := 27, nC2 := 2, nC1 := 1, openings := [Opening.identity, Opening.successor], tau := [0, 1, 2, 3, 4] }
  protocol := { logBlowup := 14, queries := 19, queryBlocks := 8, queryDraws := 64, oodPoints := 2, oodMaxAttempts := 16, sumcheckDegree := 28, preC2 := 4, postC2 := 12, zk := true, maskCol := 29, zc := 5, thetaIndex := 4, foldLogArity := [2, 2], lanes := 11, helpers := 0, links := 0, linkDegree := 0 }
  pubs := [PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base]
  consts := []
  rowSets := []
  tables := []
  nRegs := 103
  version := 2
  masked := true
  interval := true
  active := [(0, 922)]
  lanesOk := false
  domains := { seed := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 67, 73, 82, 67, 85, 73, 84, 58, 83, 69, 69, 68], opening := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 67, 73, 82, 67, 85, 73, 84, 58, 79, 80, 69, 78, 73, 78, 71], variant := 1 }
  slotNodes := (336, 336, 300)
  code := [op1, op2, op3, op4, op5, op6, op7, op8, op9, op10,
    op11, op12, op13, op14, op15, op16, op17, op18, op19, op20,
    op21, op22, op23, op24, op25, op26, op27, op28, op29, op30,
    op31, op32, op33, op34, op35, op36, op37, op38, op39, op40,
    op41, op42, op43, op44, op45, op46, op47, op48, op49, op50,
    op51, op52, op53]

def hint1 : Cert.Hint := ⟨2, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s1 := Cert.save (Cert.next d Cert.start op1) hint1
theorem check1 : Cert.Covers d Cert.start [op1] s1 :=
  Cert.certify d Cert.start op1 hint1 (Eq.refl true)

def hint2 : Cert.Hint := ⟨3, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s2 := Cert.save (Cert.next d s1 op2) hint2
theorem check2 : Cert.Covers d s1 [op2] s2 :=
  Cert.certify d s1 op2 hint2 (Eq.refl true)

def hint3 : Cert.Hint := ⟨4, List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s3 := Cert.save (Cert.next d s2 op3) hint3
theorem check3 : Cert.Covers d s2 [op3] s3 :=
  Cert.certify d s2 op3 hint3 (Eq.refl true)

def hint4 : Cert.Hint := ⟨28, List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s4 := Cert.save (Cert.next d s3 op4) hint4
theorem check4 : Cert.Covers d s3 [op4] s4 :=
  Cert.certify d s3 op4 hint4 (Eq.refl true)

def hint5 : Cert.Hint := ⟨52, List.replicate 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], false⟩
def s5 := Cert.save (Cert.next d s4 op5) hint5
theorem check5 : Cert.Covers d s4 [op5] s5 :=
  Cert.certify d s4 op5 hint5 (Eq.refl true)

def hint6 : Cert.Hint := ⟨76, List.replicate 3 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s6 := Cert.save (Cert.next d s5 op6) hint6
theorem check6 : Cert.Covers d s5 [op6] s6 :=
  Cert.certify d s5 op6 hint6 (Eq.refl true)

-- selprod block
def hint7 : Cert.Hint := ⟨79, List.replicate 16 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], false⟩
def s7 := Cert.save (Cert.next d s6 op7) hint7
theorem check7 : Cert.Covers d s6 [op7] s7 :=
  Cert.certify d s6 op7 hint7 (Eq.refl true)

-- selprod block
def hint8 : Cert.Hint := ⟨95, List.replicate 2 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], false⟩
def s8 := Cert.save (Cert.next d s7 op8) hint8
theorem check8 : Cert.Covers d s7 [op8] s8 :=
  Cert.certify d s7 op8 hint8 (Eq.refl true)

-- selprod block
def hint9 : Cert.Hint := ⟨97, List.replicate 2 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], false⟩
def s9 := Cert.save (Cert.next d s8 op9) hint9
theorem check9 : Cert.Covers d s8 [op9] s9 :=
  Cert.certify d s8 op9 hint9 (Eq.refl true)

def hint10 : Cert.Hint := ⟨95, [[0, 1, 1, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s10 := Cert.save (Cert.next d s9 op10) hint10
theorem check10 : Cert.Covers d s9 [op10] s10 :=
  Cert.certify d s9 op10 hint10 (Eq.refl true)

-- selprod block
def hint11 : Cert.Hint := ⟨96, List.replicate 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩
def s11 := Cert.save (Cert.next d s10 op11) hint11
theorem check11 : Cert.Covers d s10 [op11] s11 :=
  Cert.certify d s10 op11 hint11 (Eq.refl true)

def hint12 : Cert.Hint := ⟨95, [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s12 := Cert.save (Cert.next d s11 op12) hint12
theorem check12 : Cert.Covers d s11 [op12] s12 :=
  Cert.certify d s11 op12 hint12 (Eq.refl true)

-- pos2 block
def hint13 : Cert.Hint := ⟨96, [[26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [6, 6, 6, 5, 5, 5, 6, 6, 6, 6]], true⟩
def s13 := Cert.save (Cert.next d s12 op13) hint13
theorem check13 : Cert.Covers d s12 [op13] s13 :=
  Cert.certify d s12 op13 hint13 (Eq.refl true)

def hint14 : Cert.Hint := ⟨0, [], false⟩
def s14 := Cert.save (Cert.next d s13 op14) hint14
theorem check14 : Cert.Covers d s13 [op14] s14 :=
  Cert.certify d s13 op14 hint14 (Eq.refl true)

def hint15 : Cert.Hint := ⟨0, [], false⟩
def s15 := Cert.save (Cert.next d s14 op15) hint15
theorem check15 : Cert.Covers d s14 [op15] s15 :=
  Cert.certify d s14 op15 hint15 (Eq.refl true)

def hint16 : Cert.Hint := ⟨0, [], false⟩
def s16 := Cert.save (Cert.next d s15 op16) hint16
theorem check16 : Cert.Covers d s15 [op16] s16 :=
  Cert.certify d s15 op16 hint16 (Eq.refl true)

def hint17 : Cert.Hint := ⟨0, [], false⟩
def s17 := Cert.save (Cert.next d s16 op17) hint17
theorem check17 : Cert.Covers d s16 [op17] s17 :=
  Cert.certify d s16 op17 hint17 (Eq.refl true)

def hint18 : Cert.Hint := ⟨0, [], false⟩
def s18 := Cert.save (Cert.next d s17 op18) hint18
theorem check18 : Cert.Covers d s17 [op18] s18 :=
  Cert.certify d s17 op18 hint18 (Eq.refl true)

def hint19 : Cert.Hint := ⟨0, [], false⟩
def s19 := Cert.save (Cert.next d s18 op19) hint19
theorem check19 : Cert.Covers d s18 [op19] s19 :=
  Cert.certify d s18 op19 hint19 (Eq.refl true)

def hint20 : Cert.Hint := ⟨0, [], false⟩
def s20 := Cert.save (Cert.next d s19 op20) hint20
theorem check20 : Cert.Covers d s19 [op20] s20 :=
  Cert.certify d s19 op20 hint20 (Eq.refl true)

def hint21 : Cert.Hint := ⟨28, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s21 := Cert.save (Cert.next d s20 op21) hint21
theorem check21 : Cert.Covers d s20 [op21] s21 :=
  Cert.certify d s20 op21 hint21 (Eq.refl true)

def hint22 : Cert.Hint := ⟨28, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s22 := Cert.save (Cert.next d s21 op22) hint22
theorem check22 : Cert.Covers d s21 [op22] s22 :=
  Cert.certify d s21 op22 hint22 (Eq.refl true)

def hint23 : Cert.Hint := ⟨29, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s23 := Cert.save (Cert.next d s22 op23) hint23
theorem check23 : Cert.Covers d s22 [op23] s23 :=
  Cert.certify d s22 op23 hint23 (Eq.refl true)

def hint24 : Cert.Hint := ⟨29, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s24 := Cert.save (Cert.next d s23 op24) hint24
theorem check24 : Cert.Covers d s23 [op24] s24 :=
  Cert.certify d s23 op24 hint24 (Eq.refl true)

def hint25 : Cert.Hint := ⟨30, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s25 := Cert.save (Cert.next d s24 op25) hint25
theorem check25 : Cert.Covers d s24 [op25] s25 :=
  Cert.certify d s24 op25 hint25 (Eq.refl true)

def hint26 : Cert.Hint := ⟨30, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s26 := Cert.save (Cert.next d s25 op26) hint26
theorem check26 : Cert.Covers d s25 [op26] s26 :=
  Cert.certify d s25 op26 hint26 (Eq.refl true)

def hint27 : Cert.Hint := ⟨31, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s27 := Cert.save (Cert.next d s26 op27) hint27
theorem check27 : Cert.Covers d s26 [op27] s27 :=
  Cert.certify d s26 op27 hint27 (Eq.refl true)

def hint28 : Cert.Hint := ⟨31, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s28 := Cert.save (Cert.next d s27 op28) hint28
theorem check28 : Cert.Covers d s27 [op28] s28 :=
  Cert.certify d s27 op28 hint28 (Eq.refl true)

def hint29 : Cert.Hint := ⟨28, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s29 := Cert.save (Cert.next d s28 op29) hint29
theorem check29 : Cert.Covers d s28 [op29] s29 :=
  Cert.certify d s28 op29 hint29 (Eq.refl true)

def hint30 : Cert.Hint := ⟨28, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s30 := Cert.save (Cert.next d s29 op30) hint30
theorem check30 : Cert.Covers d s29 [op30] s30 :=
  Cert.certify d s29 op30 hint30 (Eq.refl true)

def hint31 : Cert.Hint := ⟨0, [], false⟩
def s31 := Cert.save (Cert.next d s30 op31) hint31
theorem check31 : Cert.Covers d s30 [op31] s31 :=
  Cert.certify d s30 op31 hint31 (Eq.refl true)

def hint32 : Cert.Hint := ⟨28, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s32 := Cert.save (Cert.next d s31 op32) hint32
theorem check32 : Cert.Covers d s31 [op32] s32 :=
  Cert.certify d s31 op32 hint32 (Eq.refl true)

def hint33 : Cert.Hint := ⟨28, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s33 := Cert.save (Cert.next d s32 op33) hint33
theorem check33 : Cert.Covers d s32 [op33] s33 :=
  Cert.certify d s32 op33 hint33 (Eq.refl true)

def hint34 : Cert.Hint := ⟨29, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s34 := Cert.save (Cert.next d s33 op34) hint34
theorem check34 : Cert.Covers d s33 [op34] s34 :=
  Cert.certify d s33 op34 hint34 (Eq.refl true)

def hint35 : Cert.Hint := ⟨29, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s35 := Cert.save (Cert.next d s34 op35) hint35
theorem check35 : Cert.Covers d s34 [op35] s35 :=
  Cert.certify d s34 op35 hint35 (Eq.refl true)

def hint36 : Cert.Hint := ⟨30, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s36 := Cert.save (Cert.next d s35 op36) hint36
theorem check36 : Cert.Covers d s35 [op36] s36 :=
  Cert.certify d s35 op36 hint36 (Eq.refl true)

def hint37 : Cert.Hint := ⟨30, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s37 := Cert.save (Cert.next d s36 op37) hint37
theorem check37 : Cert.Covers d s36 [op37] s37 :=
  Cert.certify d s36 op37 hint37 (Eq.refl true)

def hint38 : Cert.Hint := ⟨31, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s38 := Cert.save (Cert.next d s37 op38) hint38
theorem check38 : Cert.Covers d s37 [op38] s38 :=
  Cert.certify d s37 op38 hint38 (Eq.refl true)

def hint39 : Cert.Hint := ⟨31, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s39 := Cert.save (Cert.next d s38 op39) hint39
theorem check39 : Cert.Covers d s38 [op39] s39 :=
  Cert.certify d s38 op39 hint39 (Eq.refl true)

def hint40 : Cert.Hint := ⟨28, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s40 := Cert.save (Cert.next d s39 op40) hint40
theorem check40 : Cert.Covers d s39 [op40] s40 :=
  Cert.certify d s39 op40 hint40 (Eq.refl true)

def hint41 : Cert.Hint := ⟨29, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s41 := Cert.save (Cert.next d s40 op41) hint41
theorem check41 : Cert.Covers d s40 [op41] s41 :=
  Cert.certify d s40 op41 hint41 (Eq.refl true)

def hint42 : Cert.Hint := ⟨30, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s42 := Cert.save (Cert.next d s41 op42) hint42
theorem check42 : Cert.Covers d s41 [op42] s42 :=
  Cert.certify d s41 op42 hint42 (Eq.refl true)

def hint43 : Cert.Hint := ⟨28, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s43 := Cert.save (Cert.next d s42 op43) hint43
theorem check43 : Cert.Covers d s42 [op43] s43 :=
  Cert.certify d s42 op43 hint43 (Eq.refl true)

def hint44 : Cert.Hint := ⟨0, [], false⟩
def s44 := Cert.save (Cert.next d s43 op44) hint44
theorem check44 : Cert.Covers d s43 [op44] s44 :=
  Cert.certify d s43 op44 hint44 (Eq.refl true)

def hint45 : Cert.Hint := ⟨28, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s45 := Cert.save (Cert.next d s44 op45) hint45
theorem check45 : Cert.Covers d s44 [op45] s45 :=
  Cert.certify d s44 op45 hint45 (Eq.refl true)

def hint46 : Cert.Hint := ⟨28, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s46 := Cert.save (Cert.next d s45 op46) hint46
theorem check46 : Cert.Covers d s45 [op46] s46 :=
  Cert.certify d s45 op46 hint46 (Eq.refl true)

def hint47 : Cert.Hint := ⟨29, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s47 := Cert.save (Cert.next d s46 op47) hint47
theorem check47 : Cert.Covers d s46 [op47] s47 :=
  Cert.certify d s46 op47 hint47 (Eq.refl true)

def hint48 : Cert.Hint := ⟨29, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s48 := Cert.save (Cert.next d s47 op48) hint48
theorem check48 : Cert.Covers d s47 [op48] s48 :=
  Cert.certify d s47 op48 hint48 (Eq.refl true)

def hint49 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s49 := Cert.save (Cert.next d s48 op49) hint49
theorem check49 : Cert.Covers d s48 [op49] s49 :=
  Cert.certify d s48 op49 hint49 (Eq.refl true)

def hint50 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s50 := Cert.save (Cert.next d s49 op50) hint50
theorem check50 : Cert.Covers d s49 [op50] s50 :=
  Cert.certify d s49 op50 hint50 (Eq.refl true)

def hint51 : Cert.Hint := ⟨0, [], false⟩
def s51 := Cert.save (Cert.next d s50 op51) hint51
theorem check51 : Cert.Covers d s50 [op51] s51 :=
  Cert.certify d s50 op51 hint51 (Eq.refl true)

def hint52 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s52 := Cert.save (Cert.next d s51 op52) hint52
theorem check52 : Cert.Covers d s51 [op52] s52 :=
  Cert.certify d s51 op52 hint52 (Eq.refl true)

def hint53 : Cert.Hint := ⟨0, [], false⟩
def s53 := Cert.save (Cert.next d s52 op53) hint53
theorem check53 : Cert.Covers d s52 [op53] s53 :=
  Cert.certify d s52 op53 hint53 (Eq.refl true)

theorem block1 : Cert.Covers d Cert.start [op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, op11, op12, op13, op14, op15, op16, op17, op18, op19, op20, op21, op22, op23, op24] s24 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check1 check2) (Cert.join check3 check4)) (Cert.join (Cert.join check5 check6) (Cert.join check7 check8))) (Cert.join (Cert.join (Cert.join check9 check10) (Cert.join check11 check12)) (Cert.join (Cert.join check13 check14) (Cert.join check15 check16)))) (Cert.join (Cert.join (Cert.join check17 check18) (Cert.join check19 check20)) (Cert.join (Cert.join check21 check22) (Cert.join check23 check24))))

theorem block25 : Cert.Covers d s24 [op25, op26, op27, op28, op29, op30, op31, op32, op33, op34, op35, op36, op37, op38, op39, op40, op41, op42, op43, op44, op45, op46, op47, op48] s48 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check25 check26) (Cert.join check27 check28)) (Cert.join (Cert.join check29 check30) (Cert.join check31 check32))) (Cert.join (Cert.join (Cert.join check33 check34) (Cert.join check35 check36)) (Cert.join (Cert.join check37 check38) (Cert.join check39 check40)))) (Cert.join (Cert.join (Cert.join check41 check42) (Cert.join check43 check44)) (Cert.join (Cert.join check45 check46) (Cert.join check47 check48))))

theorem block49 : Cert.Covers d s48 [op49, op50, op51, op52, op53] s53 :=
  (Cert.join (Cert.join (Cert.join check49 check50) (Cert.join check51 check52)) check53)

theorem certified : Cert.Covers d Cert.start d.code s53 :=
  (Cert.join (Cert.join block1 block25) block49)

#print axioms certified
end StarkGen.FiatShamir.Discharge.Fixtures.Preimage
