import StarkGen.Bytecode.WalkCertificate
import StarkGen.Bytecode.PaymentData

-- make_fixtures.py from chain, SHA-256 8dd2760380b1e20cf2842f41b5e53691d89f14137d4fb483ba9042c72664a0f7
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge.Fixtures.Chain
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op1 : Instr := .ldcols 2 0 24 0
def op2 : Instr := .ldcols 26 24 3 0
def op3 : Instr := .ldcols 29 0 24 1
def op4 : Instr := .selprod 53 6 4
def op5 : Instr := .pos2 69 2 29 2 26 1 53 0
def op6 : Instr := .emit 69
def op7 : Instr := .emit 70
def op8 : Instr := .emit 71
def op9 : Instr := .emit 72
def op10 : Instr := .emit 73
def op11 : Instr := .emit 74
def op12 : Instr := .emit 75
def op13 : Instr := .sum 76 [64, 65, 66, 67, 68]
def op14 : Instr := .rowsel 77 1023
def op15 : Instr := .sub 78 76 77
def op16 : Instr := .rowsel 79 0
def op17 : Instr := .rowsel 80 1019
def op18 : Instr := .sub 81 29 2
def op19 : Instr := .ldpub 82 0
def op20 : Instr := .sub 83 2 82
def op21 : Instr := .ldpub 84 24
def op22 : Instr := .sub 85 2 84
def op23 : Instr := .sub 86 30 3
def op24 : Instr := .ldpub 87 1
def op25 : Instr := .sub 88 3 87
def op26 : Instr := .ldpub 89 25
def op27 : Instr := .sub 90 3 89
def op28 : Instr := .sub 91 31 4
def op29 : Instr := .ldpub 92 2
def op30 : Instr := .sub 93 4 92
def op31 : Instr := .ldpub 94 26
def op32 : Instr := .sub 95 4 94
def op33 : Instr := .sub 96 32 5
def op34 : Instr := .ldpub 97 3
def op35 : Instr := .sub 98 5 97
def op36 : Instr := .ldpub 99 27
def op37 : Instr := .sub 100 5 99
def op38 : Instr := .sub 101 33 6
def op39 : Instr := .ldpub 102 4
def op40 : Instr := .sub 103 6 102
def op41 : Instr := .ldpub 104 28
def op42 : Instr := .sub 105 6 104
def op43 : Instr := .sub 106 34 7
def op44 : Instr := .ldpub 107 5
def op45 : Instr := .sub 108 7 107
def op46 : Instr := .ldpub 109 29
def op47 : Instr := .sub 110 7 109
def op48 : Instr := .sub 111 35 8
def op49 : Instr := .ldpub 112 6
def op50 : Instr := .sub 113 8 112
def op51 : Instr := .ldpub 114 30
def op52 : Instr := .sub 115 8 114
def op53 : Instr := .sub 116 36 9
def op54 : Instr := .ldpub 117 7
def op55 : Instr := .sub 118 9 117
def op56 : Instr := .ldpub 119 31
def op57 : Instr := .sub 120 9 119
def op58 : Instr := .sub 121 37 10
def op59 : Instr := .ldpub 122 8
def op60 : Instr := .sub 123 10 122
def op61 : Instr := .ldpub 124 32
def op62 : Instr := .sub 125 10 124
def op63 : Instr := .sub 126 38 11
def op64 : Instr := .ldpub 127 9
def op65 : Instr := .sub 128 11 127
def op66 : Instr := .ldpub 129 33
def op67 : Instr := .sub 130 11 129
def op68 : Instr := .sub 131 39 12
def op69 : Instr := .ldpub 132 10
def op70 : Instr := .sub 133 12 132
def op71 : Instr := .ldpub 134 34
def op72 : Instr := .sub 135 12 134
def op73 : Instr := .sub 136 40 13
def op74 : Instr := .ldpub 137 11
def op75 : Instr := .sub 138 13 137
def op76 : Instr := .ldpub 139 35
def op77 : Instr := .sub 140 13 139
def op78 : Instr := .sub 141 41 14
def op79 : Instr := .ldpub 142 12
def op80 : Instr := .sub 143 14 142
def op81 : Instr := .ldpub 144 36
def op82 : Instr := .sub 145 14 144
def op83 : Instr := .sub 146 42 15
def op84 : Instr := .ldpub 147 13
def op85 : Instr := .sub 148 15 147
def op86 : Instr := .ldpub 149 37
def op87 : Instr := .sub 150 15 149
def op88 : Instr := .sub 151 43 16
def op89 : Instr := .ldpub 152 14
def op90 : Instr := .sub 153 16 152
def op91 : Instr := .ldpub 154 38
def op92 : Instr := .sub 155 16 154
def op93 : Instr := .sub 156 44 17
def op94 : Instr := .ldpub 157 15
def op95 : Instr := .sub 158 17 157
def op96 : Instr := .ldpub 159 39
def op97 : Instr := .sub 160 17 159
def op98 : Instr := .sub 161 45 18
def op99 : Instr := .ldpub 162 16
def op100 : Instr := .sub 163 18 162
def op101 : Instr := .ldpub 164 40
def op102 : Instr := .sub 165 18 164
def op103 : Instr := .sub 166 46 19
def op104 : Instr := .ldpub 167 17
def op105 : Instr := .sub 168 19 167
def op106 : Instr := .ldpub 169 41
def op107 : Instr := .sub 170 19 169
def op108 : Instr := .sub 171 47 20
def op109 : Instr := .ldpub 172 18
def op110 : Instr := .sub 173 20 172
def op111 : Instr := .ldpub 174 42
def op112 : Instr := .sub 175 20 174
def op113 : Instr := .sub 176 48 21
def op114 : Instr := .ldpub 177 19
def op115 : Instr := .sub 178 21 177
def op116 : Instr := .ldpub 179 43
def op117 : Instr := .sub 180 21 179
def op118 : Instr := .sub 181 49 22
def op119 : Instr := .ldpub 182 20
def op120 : Instr := .sub 183 22 182
def op121 : Instr := .ldpub 184 44
def op122 : Instr := .sub 185 22 184
def op123 : Instr := .sub 186 50 23
def op124 : Instr := .ldpub 187 21
def op125 : Instr := .sub 188 23 187
def op126 : Instr := .ldpub 189 45
def op127 : Instr := .sub 190 23 189
def op128 : Instr := .sub 191 51 24
def op129 : Instr := .ldpub 192 22
def op130 : Instr := .sub 193 24 192
def op131 : Instr := .ldpub 194 46
def op132 : Instr := .sub 195 24 194
def op133 : Instr := .sub 196 52 25
def op134 : Instr := .ldpub 197 23
def op135 : Instr := .sub 198 25 197
def op136 : Instr := .ldpub 199 47
def op137 : Instr := .sub 200 25 199
def op138 : Instr := .pma 201 0 78 81 86 91 96
def op139 : Instr := .emit 201
def op140 : Instr := .pma 202 0 78 101 106 111 116
def op141 : Instr := .emit 202
def op142 : Instr := .pma 203 0 78 121 126 131 136
def op143 : Instr := .emit 203
def op144 : Instr := .pma 204 0 78 141 146 151 156
def op145 : Instr := .emit 204
def op146 : Instr := .pma 205 0 78 161 166 171 176
def op147 : Instr := .emit 205
def op148 : Instr := .pma 206 0 78 181 186 191 196
def op149 : Instr := .emit 206
def op150 : Instr := .pma 207 0 79 83 88 93 98
def op151 : Instr := .emit 207
def op152 : Instr := .pma 208 0 79 103 108 113 118
def op153 : Instr := .emit 208
def op154 : Instr := .pma 209 0 79 123 128 133 138
def op155 : Instr := .emit 209
def op156 : Instr := .pma 210 0 79 143 148 153 158
def op157 : Instr := .emit 210
def op158 : Instr := .pma 211 0 79 163 168 173 178
def op159 : Instr := .emit 211
def op160 : Instr := .pma 212 0 79 183 188 193 198
def op161 : Instr := .emit 212
def op162 : Instr := .pma 213 0 80 85 90 95 100
def op163 : Instr := .emit 213
def op164 : Instr := .pma 214 0 80 105 110 115 120
def op165 : Instr := .emit 214
def op166 : Instr := .pma 215 0 80 125 130 135 140
def op167 : Instr := .emit 215
def op168 : Instr := .pma 216 0 80 145 150 155 160
def op169 : Instr := .emit 216
def op170 : Instr := .pma 217 0 80 165 170 175 180
def op171 : Instr := .emit 217
def op172 : Instr := .pma 218 0 80 185 190 195 200
def op173 : Instr := .emit 218

def d : Description where
  poseidon := some Payment.params
  shape := { n := 10, nBase := 27, nC2 := 1, nC1 := 1, openings := [Opening.identity, Opening.successor], tau := [0, 1, 2, 3, 4] }
  protocol := { logBlowup := 14, queries := 21, queryBlocks := 8, queryDraws := 64, oodPoints := 2, oodMaxAttempts := 16, sumcheckDegree := 27, preC2 := 4, postC2 := 12, zk := true, maskCol := 28, zc := 5, thetaIndex := 4, foldLogArity := [2, 2], lanes := 25, helpers := 0, links := 0, linkDegree := 0 }
  pubs := [PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base]
  consts := []
  rowSets := []
  tables := []
  nRegs := 219
  version := 1
  masked := false
  interval := false
  active := []
  lanesOk := false
  domains := { seed := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 84, 69, 83, 84, 58, 83, 69, 69, 68], opening := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 84, 69, 83, 84, 58, 79, 80, 69, 78, 73, 78, 71], variant := 1 }
  slotNodes := (462, 462, 462)
  code := [op1, op2, op3, op4, op5, op6, op7, op8, op9, op10,
    op11, op12, op13, op14, op15, op16, op17, op18, op19, op20,
    op21, op22, op23, op24, op25, op26, op27, op28, op29, op30,
    op31, op32, op33, op34, op35, op36, op37, op38, op39, op40,
    op41, op42, op43, op44, op45, op46, op47, op48, op49, op50,
    op51, op52, op53, op54, op55, op56, op57, op58, op59, op60,
    op61, op62, op63, op64, op65, op66, op67, op68, op69, op70,
    op71, op72, op73, op74, op75, op76, op77, op78, op79, op80,
    op81, op82, op83, op84, op85, op86, op87, op88, op89, op90,
    op91, op92, op93, op94, op95, op96, op97, op98, op99, op100,
    op101, op102, op103, op104, op105, op106, op107, op108, op109, op110,
    op111, op112, op113, op114, op115, op116, op117, op118, op119, op120,
    op121, op122, op123, op124, op125, op126, op127, op128, op129, op130,
    op131, op132, op133, op134, op135, op136, op137, op138, op139, op140,
    op141, op142, op143, op144, op145, op146, op147, op148, op149, op150,
    op151, op152, op153, op154, op155, op156, op157, op158, op159, op160,
    op161, op162, op163, op164, op165, op166, op167, op168, op169, op170,
    op171, op172, op173]

def hint1 : Cert.Hint := ⟨2, List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s1 := Cert.save (Cert.next d Cert.start op1) hint1
theorem check1 : Cert.Covers d Cert.start [op1] s1 :=
  Cert.certify d Cert.start op1 hint1 (Eq.refl true)

def hint2 : Cert.Hint := ⟨26, List.replicate 3 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s2 := Cert.save (Cert.next d s1 op2) hint2
theorem check2 : Cert.Covers d s1 [op2] s2 :=
  Cert.certify d s1 op2 hint2 (Eq.refl true)

def hint3 : Cert.Hint := ⟨29, List.replicate 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], false⟩
def s3 := Cert.save (Cert.next d s2 op3) hint3
theorem check3 : Cert.Covers d s2 [op3] s3 :=
  Cert.certify d s2 op3 hint3 (Eq.refl true)

-- selprod block
def hint4 : Cert.Hint := ⟨53, List.replicate 16 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], false⟩
def s4 := Cert.save (Cert.next d s3 op4) hint4
theorem check4 : Cert.Covers d s3 [op4] s4 :=
  Cert.certify d s3 op4 hint4 (Eq.refl true)

-- pos2 block
def hint5 : Cert.Hint := ⟨69, [[25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6]], true⟩
def s5 := Cert.save (Cert.next d s4 op5) hint5
theorem check5 : Cert.Covers d s4 [op5] s5 :=
  Cert.certify d s4 op5 hint5 (Eq.refl true)

def hint6 : Cert.Hint := ⟨0, [], false⟩
def s6 := Cert.save (Cert.next d s5 op6) hint6
theorem check6 : Cert.Covers d s5 [op6] s6 :=
  Cert.certify d s5 op6 hint6 (Eq.refl true)

def hint7 : Cert.Hint := ⟨0, [], false⟩
def s7 := Cert.save (Cert.next d s6 op7) hint7
theorem check7 : Cert.Covers d s6 [op7] s7 :=
  Cert.certify d s6 op7 hint7 (Eq.refl true)

def hint8 : Cert.Hint := ⟨0, [], false⟩
def s8 := Cert.save (Cert.next d s7 op8) hint8
theorem check8 : Cert.Covers d s7 [op8] s8 :=
  Cert.certify d s7 op8 hint8 (Eq.refl true)

def hint9 : Cert.Hint := ⟨0, [], false⟩
def s9 := Cert.save (Cert.next d s8 op9) hint9
theorem check9 : Cert.Covers d s8 [op9] s9 :=
  Cert.certify d s8 op9 hint9 (Eq.refl true)

def hint10 : Cert.Hint := ⟨0, [], false⟩
def s10 := Cert.save (Cert.next d s9 op10) hint10
theorem check10 : Cert.Covers d s9 [op10] s10 :=
  Cert.certify d s9 op10 hint10 (Eq.refl true)

def hint11 : Cert.Hint := ⟨0, [], false⟩
def s11 := Cert.save (Cert.next d s10 op11) hint11
theorem check11 : Cert.Covers d s10 [op11] s11 :=
  Cert.certify d s10 op11 hint11 (Eq.refl true)

def hint12 : Cert.Hint := ⟨0, [], false⟩
def s12 := Cert.save (Cert.next d s11 op12) hint12
theorem check12 : Cert.Covers d s11 [op12] s12 :=
  Cert.certify d s11 op12 hint12 (Eq.refl true)

def hint13 : Cert.Hint := ⟨76, [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1]], true⟩
def s13 := Cert.save (Cert.next d s12 op13) hint13
theorem check13 : Cert.Covers d s12 [op13] s13 :=
  Cert.certify d s12 op13 hint13 (Eq.refl true)

def hint14 : Cert.Hint := ⟨77, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s14 := Cert.save (Cert.next d s13 op14) hint14
theorem check14 : Cert.Covers d s13 [op14] s14 :=
  Cert.certify d s13 op14 hint14 (Eq.refl true)

def hint15 : Cert.Hint := ⟨78, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s15 := Cert.save (Cert.next d s14 op15) hint15
theorem check15 : Cert.Covers d s14 [op15] s15 :=
  Cert.certify d s14 op15 hint15 (Eq.refl true)

def hint16 : Cert.Hint := ⟨79, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s16 := Cert.save (Cert.next d s15 op16) hint16
theorem check16 : Cert.Covers d s15 [op16] s16 :=
  Cert.certify d s15 op16 hint16 (Eq.refl true)

def hint17 : Cert.Hint := ⟨80, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s17 := Cert.save (Cert.next d s16 op17) hint17
theorem check17 : Cert.Covers d s16 [op17] s17 :=
  Cert.certify d s16 op17 hint17 (Eq.refl true)

def hint18 : Cert.Hint := ⟨81, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s18 := Cert.save (Cert.next d s17 op18) hint18
theorem check18 : Cert.Covers d s17 [op18] s18 :=
  Cert.certify d s17 op18 hint18 (Eq.refl true)

def hint19 : Cert.Hint := ⟨82, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s19 := Cert.save (Cert.next d s18 op19) hint19
theorem check19 : Cert.Covers d s18 [op19] s19 :=
  Cert.certify d s18 op19 hint19 (Eq.refl true)

def hint20 : Cert.Hint := ⟨83, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s20 := Cert.save (Cert.next d s19 op20) hint20
theorem check20 : Cert.Covers d s19 [op20] s20 :=
  Cert.certify d s19 op20 hint20 (Eq.refl true)

def hint21 : Cert.Hint := ⟨84, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s21 := Cert.save (Cert.next d s20 op21) hint21
theorem check21 : Cert.Covers d s20 [op21] s21 :=
  Cert.certify d s20 op21 hint21 (Eq.refl true)

def hint22 : Cert.Hint := ⟨85, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s22 := Cert.save (Cert.next d s21 op22) hint22
theorem check22 : Cert.Covers d s21 [op22] s22 :=
  Cert.certify d s21 op22 hint22 (Eq.refl true)

def hint23 : Cert.Hint := ⟨86, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s23 := Cert.save (Cert.next d s22 op23) hint23
theorem check23 : Cert.Covers d s22 [op23] s23 :=
  Cert.certify d s22 op23 hint23 (Eq.refl true)

def hint24 : Cert.Hint := ⟨87, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s24 := Cert.save (Cert.next d s23 op24) hint24
theorem check24 : Cert.Covers d s23 [op24] s24 :=
  Cert.certify d s23 op24 hint24 (Eq.refl true)

def hint25 : Cert.Hint := ⟨88, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s25 := Cert.save (Cert.next d s24 op25) hint25
theorem check25 : Cert.Covers d s24 [op25] s25 :=
  Cert.certify d s24 op25 hint25 (Eq.refl true)

def hint26 : Cert.Hint := ⟨89, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s26 := Cert.save (Cert.next d s25 op26) hint26
theorem check26 : Cert.Covers d s25 [op26] s26 :=
  Cert.certify d s25 op26 hint26 (Eq.refl true)

def hint27 : Cert.Hint := ⟨90, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s27 := Cert.save (Cert.next d s26 op27) hint27
theorem check27 : Cert.Covers d s26 [op27] s27 :=
  Cert.certify d s26 op27 hint27 (Eq.refl true)

def hint28 : Cert.Hint := ⟨91, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s28 := Cert.save (Cert.next d s27 op28) hint28
theorem check28 : Cert.Covers d s27 [op28] s28 :=
  Cert.certify d s27 op28 hint28 (Eq.refl true)

def hint29 : Cert.Hint := ⟨92, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s29 := Cert.save (Cert.next d s28 op29) hint29
theorem check29 : Cert.Covers d s28 [op29] s29 :=
  Cert.certify d s28 op29 hint29 (Eq.refl true)

def hint30 : Cert.Hint := ⟨93, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s30 := Cert.save (Cert.next d s29 op30) hint30
theorem check30 : Cert.Covers d s29 [op30] s30 :=
  Cert.certify d s29 op30 hint30 (Eq.refl true)

def hint31 : Cert.Hint := ⟨94, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s31 := Cert.save (Cert.next d s30 op31) hint31
theorem check31 : Cert.Covers d s30 [op31] s31 :=
  Cert.certify d s30 op31 hint31 (Eq.refl true)

def hint32 : Cert.Hint := ⟨95, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s32 := Cert.save (Cert.next d s31 op32) hint32
theorem check32 : Cert.Covers d s31 [op32] s32 :=
  Cert.certify d s31 op32 hint32 (Eq.refl true)

def hint33 : Cert.Hint := ⟨96, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s33 := Cert.save (Cert.next d s32 op33) hint33
theorem check33 : Cert.Covers d s32 [op33] s33 :=
  Cert.certify d s32 op33 hint33 (Eq.refl true)

def hint34 : Cert.Hint := ⟨97, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s34 := Cert.save (Cert.next d s33 op34) hint34
theorem check34 : Cert.Covers d s33 [op34] s34 :=
  Cert.certify d s33 op34 hint34 (Eq.refl true)

def hint35 : Cert.Hint := ⟨98, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s35 := Cert.save (Cert.next d s34 op35) hint35
theorem check35 : Cert.Covers d s34 [op35] s35 :=
  Cert.certify d s34 op35 hint35 (Eq.refl true)

def hint36 : Cert.Hint := ⟨99, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s36 := Cert.save (Cert.next d s35 op36) hint36
theorem check36 : Cert.Covers d s35 [op36] s36 :=
  Cert.certify d s35 op36 hint36 (Eq.refl true)

def hint37 : Cert.Hint := ⟨100, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s37 := Cert.save (Cert.next d s36 op37) hint37
theorem check37 : Cert.Covers d s36 [op37] s37 :=
  Cert.certify d s36 op37 hint37 (Eq.refl true)

def hint38 : Cert.Hint := ⟨101, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s38 := Cert.save (Cert.next d s37 op38) hint38
theorem check38 : Cert.Covers d s37 [op38] s38 :=
  Cert.certify d s37 op38 hint38 (Eq.refl true)

def hint39 : Cert.Hint := ⟨102, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s39 := Cert.save (Cert.next d s38 op39) hint39
theorem check39 : Cert.Covers d s38 [op39] s39 :=
  Cert.certify d s38 op39 hint39 (Eq.refl true)

def hint40 : Cert.Hint := ⟨103, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s40 := Cert.save (Cert.next d s39 op40) hint40
theorem check40 : Cert.Covers d s39 [op40] s40 :=
  Cert.certify d s39 op40 hint40 (Eq.refl true)

def hint41 : Cert.Hint := ⟨104, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s41 := Cert.save (Cert.next d s40 op41) hint41
theorem check41 : Cert.Covers d s40 [op41] s41 :=
  Cert.certify d s40 op41 hint41 (Eq.refl true)

def hint42 : Cert.Hint := ⟨105, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s42 := Cert.save (Cert.next d s41 op42) hint42
theorem check42 : Cert.Covers d s41 [op42] s42 :=
  Cert.certify d s41 op42 hint42 (Eq.refl true)

def hint43 : Cert.Hint := ⟨106, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s43 := Cert.save (Cert.next d s42 op43) hint43
theorem check43 : Cert.Covers d s42 [op43] s43 :=
  Cert.certify d s42 op43 hint43 (Eq.refl true)

def hint44 : Cert.Hint := ⟨107, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s44 := Cert.save (Cert.next d s43 op44) hint44
theorem check44 : Cert.Covers d s43 [op44] s44 :=
  Cert.certify d s43 op44 hint44 (Eq.refl true)

def hint45 : Cert.Hint := ⟨108, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s45 := Cert.save (Cert.next d s44 op45) hint45
theorem check45 : Cert.Covers d s44 [op45] s45 :=
  Cert.certify d s44 op45 hint45 (Eq.refl true)

def hint46 : Cert.Hint := ⟨109, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s46 := Cert.save (Cert.next d s45 op46) hint46
theorem check46 : Cert.Covers d s45 [op46] s46 :=
  Cert.certify d s45 op46 hint46 (Eq.refl true)

def hint47 : Cert.Hint := ⟨110, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s47 := Cert.save (Cert.next d s46 op47) hint47
theorem check47 : Cert.Covers d s46 [op47] s47 :=
  Cert.certify d s46 op47 hint47 (Eq.refl true)

def hint48 : Cert.Hint := ⟨111, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s48 := Cert.save (Cert.next d s47 op48) hint48
theorem check48 : Cert.Covers d s47 [op48] s48 :=
  Cert.certify d s47 op48 hint48 (Eq.refl true)

def hint49 : Cert.Hint := ⟨112, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s49 := Cert.save (Cert.next d s48 op49) hint49
theorem check49 : Cert.Covers d s48 [op49] s49 :=
  Cert.certify d s48 op49 hint49 (Eq.refl true)

def hint50 : Cert.Hint := ⟨113, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s50 := Cert.save (Cert.next d s49 op50) hint50
theorem check50 : Cert.Covers d s49 [op50] s50 :=
  Cert.certify d s49 op50 hint50 (Eq.refl true)

def hint51 : Cert.Hint := ⟨114, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s51 := Cert.save (Cert.next d s50 op51) hint51
theorem check51 : Cert.Covers d s50 [op51] s51 :=
  Cert.certify d s50 op51 hint51 (Eq.refl true)

def hint52 : Cert.Hint := ⟨115, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s52 := Cert.save (Cert.next d s51 op52) hint52
theorem check52 : Cert.Covers d s51 [op52] s52 :=
  Cert.certify d s51 op52 hint52 (Eq.refl true)

def hint53 : Cert.Hint := ⟨116, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s53 := Cert.save (Cert.next d s52 op53) hint53
theorem check53 : Cert.Covers d s52 [op53] s53 :=
  Cert.certify d s52 op53 hint53 (Eq.refl true)

def hint54 : Cert.Hint := ⟨117, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s54 := Cert.save (Cert.next d s53 op54) hint54
theorem check54 : Cert.Covers d s53 [op54] s54 :=
  Cert.certify d s53 op54 hint54 (Eq.refl true)

def hint55 : Cert.Hint := ⟨118, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s55 := Cert.save (Cert.next d s54 op55) hint55
theorem check55 : Cert.Covers d s54 [op55] s55 :=
  Cert.certify d s54 op55 hint55 (Eq.refl true)

def hint56 : Cert.Hint := ⟨119, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s56 := Cert.save (Cert.next d s55 op56) hint56
theorem check56 : Cert.Covers d s55 [op56] s56 :=
  Cert.certify d s55 op56 hint56 (Eq.refl true)

def hint57 : Cert.Hint := ⟨120, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s57 := Cert.save (Cert.next d s56 op57) hint57
theorem check57 : Cert.Covers d s56 [op57] s57 :=
  Cert.certify d s56 op57 hint57 (Eq.refl true)

def hint58 : Cert.Hint := ⟨121, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s58 := Cert.save (Cert.next d s57 op58) hint58
theorem check58 : Cert.Covers d s57 [op58] s58 :=
  Cert.certify d s57 op58 hint58 (Eq.refl true)

def hint59 : Cert.Hint := ⟨122, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s59 := Cert.save (Cert.next d s58 op59) hint59
theorem check59 : Cert.Covers d s58 [op59] s59 :=
  Cert.certify d s58 op59 hint59 (Eq.refl true)

def hint60 : Cert.Hint := ⟨123, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s60 := Cert.save (Cert.next d s59 op60) hint60
theorem check60 : Cert.Covers d s59 [op60] s60 :=
  Cert.certify d s59 op60 hint60 (Eq.refl true)

def hint61 : Cert.Hint := ⟨124, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s61 := Cert.save (Cert.next d s60 op61) hint61
theorem check61 : Cert.Covers d s60 [op61] s61 :=
  Cert.certify d s60 op61 hint61 (Eq.refl true)

def hint62 : Cert.Hint := ⟨125, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s62 := Cert.save (Cert.next d s61 op62) hint62
theorem check62 : Cert.Covers d s61 [op62] s62 :=
  Cert.certify d s61 op62 hint62 (Eq.refl true)

def hint63 : Cert.Hint := ⟨126, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s63 := Cert.save (Cert.next d s62 op63) hint63
theorem check63 : Cert.Covers d s62 [op63] s63 :=
  Cert.certify d s62 op63 hint63 (Eq.refl true)

def hint64 : Cert.Hint := ⟨127, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s64 := Cert.save (Cert.next d s63 op64) hint64
theorem check64 : Cert.Covers d s63 [op64] s64 :=
  Cert.certify d s63 op64 hint64 (Eq.refl true)

def hint65 : Cert.Hint := ⟨128, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s65 := Cert.save (Cert.next d s64 op65) hint65
theorem check65 : Cert.Covers d s64 [op65] s65 :=
  Cert.certify d s64 op65 hint65 (Eq.refl true)

def hint66 : Cert.Hint := ⟨129, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s66 := Cert.save (Cert.next d s65 op66) hint66
theorem check66 : Cert.Covers d s65 [op66] s66 :=
  Cert.certify d s65 op66 hint66 (Eq.refl true)

def hint67 : Cert.Hint := ⟨130, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s67 := Cert.save (Cert.next d s66 op67) hint67
theorem check67 : Cert.Covers d s66 [op67] s67 :=
  Cert.certify d s66 op67 hint67 (Eq.refl true)

def hint68 : Cert.Hint := ⟨131, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s68 := Cert.save (Cert.next d s67 op68) hint68
theorem check68 : Cert.Covers d s67 [op68] s68 :=
  Cert.certify d s67 op68 hint68 (Eq.refl true)

def hint69 : Cert.Hint := ⟨132, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s69 := Cert.save (Cert.next d s68 op69) hint69
theorem check69 : Cert.Covers d s68 [op69] s69 :=
  Cert.certify d s68 op69 hint69 (Eq.refl true)

def hint70 : Cert.Hint := ⟨133, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s70 := Cert.save (Cert.next d s69 op70) hint70
theorem check70 : Cert.Covers d s69 [op70] s70 :=
  Cert.certify d s69 op70 hint70 (Eq.refl true)

def hint71 : Cert.Hint := ⟨134, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s71 := Cert.save (Cert.next d s70 op71) hint71
theorem check71 : Cert.Covers d s70 [op71] s71 :=
  Cert.certify d s70 op71 hint71 (Eq.refl true)

def hint72 : Cert.Hint := ⟨135, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s72 := Cert.save (Cert.next d s71 op72) hint72
theorem check72 : Cert.Covers d s71 [op72] s72 :=
  Cert.certify d s71 op72 hint72 (Eq.refl true)

def hint73 : Cert.Hint := ⟨136, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s73 := Cert.save (Cert.next d s72 op73) hint73
theorem check73 : Cert.Covers d s72 [op73] s73 :=
  Cert.certify d s72 op73 hint73 (Eq.refl true)

def hint74 : Cert.Hint := ⟨137, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s74 := Cert.save (Cert.next d s73 op74) hint74
theorem check74 : Cert.Covers d s73 [op74] s74 :=
  Cert.certify d s73 op74 hint74 (Eq.refl true)

def hint75 : Cert.Hint := ⟨138, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s75 := Cert.save (Cert.next d s74 op75) hint75
theorem check75 : Cert.Covers d s74 [op75] s75 :=
  Cert.certify d s74 op75 hint75 (Eq.refl true)

def hint76 : Cert.Hint := ⟨139, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s76 := Cert.save (Cert.next d s75 op76) hint76
theorem check76 : Cert.Covers d s75 [op76] s76 :=
  Cert.certify d s75 op76 hint76 (Eq.refl true)

def hint77 : Cert.Hint := ⟨140, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s77 := Cert.save (Cert.next d s76 op77) hint77
theorem check77 : Cert.Covers d s76 [op77] s77 :=
  Cert.certify d s76 op77 hint77 (Eq.refl true)

def hint78 : Cert.Hint := ⟨141, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s78 := Cert.save (Cert.next d s77 op78) hint78
theorem check78 : Cert.Covers d s77 [op78] s78 :=
  Cert.certify d s77 op78 hint78 (Eq.refl true)

def hint79 : Cert.Hint := ⟨142, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s79 := Cert.save (Cert.next d s78 op79) hint79
theorem check79 : Cert.Covers d s78 [op79] s79 :=
  Cert.certify d s78 op79 hint79 (Eq.refl true)

def hint80 : Cert.Hint := ⟨143, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s80 := Cert.save (Cert.next d s79 op80) hint80
theorem check80 : Cert.Covers d s79 [op80] s80 :=
  Cert.certify d s79 op80 hint80 (Eq.refl true)

def hint81 : Cert.Hint := ⟨144, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s81 := Cert.save (Cert.next d s80 op81) hint81
theorem check81 : Cert.Covers d s80 [op81] s81 :=
  Cert.certify d s80 op81 hint81 (Eq.refl true)

def hint82 : Cert.Hint := ⟨145, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s82 := Cert.save (Cert.next d s81 op82) hint82
theorem check82 : Cert.Covers d s81 [op82] s82 :=
  Cert.certify d s81 op82 hint82 (Eq.refl true)

def hint83 : Cert.Hint := ⟨146, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s83 := Cert.save (Cert.next d s82 op83) hint83
theorem check83 : Cert.Covers d s82 [op83] s83 :=
  Cert.certify d s82 op83 hint83 (Eq.refl true)

def hint84 : Cert.Hint := ⟨147, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s84 := Cert.save (Cert.next d s83 op84) hint84
theorem check84 : Cert.Covers d s83 [op84] s84 :=
  Cert.certify d s83 op84 hint84 (Eq.refl true)

def hint85 : Cert.Hint := ⟨148, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s85 := Cert.save (Cert.next d s84 op85) hint85
theorem check85 : Cert.Covers d s84 [op85] s85 :=
  Cert.certify d s84 op85 hint85 (Eq.refl true)

def hint86 : Cert.Hint := ⟨149, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s86 := Cert.save (Cert.next d s85 op86) hint86
theorem check86 : Cert.Covers d s85 [op86] s86 :=
  Cert.certify d s85 op86 hint86 (Eq.refl true)

def hint87 : Cert.Hint := ⟨150, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s87 := Cert.save (Cert.next d s86 op87) hint87
theorem check87 : Cert.Covers d s86 [op87] s87 :=
  Cert.certify d s86 op87 hint87 (Eq.refl true)

def hint88 : Cert.Hint := ⟨151, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s88 := Cert.save (Cert.next d s87 op88) hint88
theorem check88 : Cert.Covers d s87 [op88] s88 :=
  Cert.certify d s87 op88 hint88 (Eq.refl true)

def hint89 : Cert.Hint := ⟨152, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s89 := Cert.save (Cert.next d s88 op89) hint89
theorem check89 : Cert.Covers d s88 [op89] s89 :=
  Cert.certify d s88 op89 hint89 (Eq.refl true)

def hint90 : Cert.Hint := ⟨153, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s90 := Cert.save (Cert.next d s89 op90) hint90
theorem check90 : Cert.Covers d s89 [op90] s90 :=
  Cert.certify d s89 op90 hint90 (Eq.refl true)

def hint91 : Cert.Hint := ⟨154, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s91 := Cert.save (Cert.next d s90 op91) hint91
theorem check91 : Cert.Covers d s90 [op91] s91 :=
  Cert.certify d s90 op91 hint91 (Eq.refl true)

def hint92 : Cert.Hint := ⟨155, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s92 := Cert.save (Cert.next d s91 op92) hint92
theorem check92 : Cert.Covers d s91 [op92] s92 :=
  Cert.certify d s91 op92 hint92 (Eq.refl true)

def hint93 : Cert.Hint := ⟨156, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s93 := Cert.save (Cert.next d s92 op93) hint93
theorem check93 : Cert.Covers d s92 [op93] s93 :=
  Cert.certify d s92 op93 hint93 (Eq.refl true)

def hint94 : Cert.Hint := ⟨157, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s94 := Cert.save (Cert.next d s93 op94) hint94
theorem check94 : Cert.Covers d s93 [op94] s94 :=
  Cert.certify d s93 op94 hint94 (Eq.refl true)

def hint95 : Cert.Hint := ⟨158, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s95 := Cert.save (Cert.next d s94 op95) hint95
theorem check95 : Cert.Covers d s94 [op95] s95 :=
  Cert.certify d s94 op95 hint95 (Eq.refl true)

def hint96 : Cert.Hint := ⟨159, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s96 := Cert.save (Cert.next d s95 op96) hint96
theorem check96 : Cert.Covers d s95 [op96] s96 :=
  Cert.certify d s95 op96 hint96 (Eq.refl true)

def hint97 : Cert.Hint := ⟨160, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s97 := Cert.save (Cert.next d s96 op97) hint97
theorem check97 : Cert.Covers d s96 [op97] s97 :=
  Cert.certify d s96 op97 hint97 (Eq.refl true)

def hint98 : Cert.Hint := ⟨161, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s98 := Cert.save (Cert.next d s97 op98) hint98
theorem check98 : Cert.Covers d s97 [op98] s98 :=
  Cert.certify d s97 op98 hint98 (Eq.refl true)

def hint99 : Cert.Hint := ⟨162, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s99 := Cert.save (Cert.next d s98 op99) hint99
theorem check99 : Cert.Covers d s98 [op99] s99 :=
  Cert.certify d s98 op99 hint99 (Eq.refl true)

def hint100 : Cert.Hint := ⟨163, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s100 := Cert.save (Cert.next d s99 op100) hint100
theorem check100 : Cert.Covers d s99 [op100] s100 :=
  Cert.certify d s99 op100 hint100 (Eq.refl true)

def hint101 : Cert.Hint := ⟨164, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s101 := Cert.save (Cert.next d s100 op101) hint101
theorem check101 : Cert.Covers d s100 [op101] s101 :=
  Cert.certify d s100 op101 hint101 (Eq.refl true)

def hint102 : Cert.Hint := ⟨165, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s102 := Cert.save (Cert.next d s101 op102) hint102
theorem check102 : Cert.Covers d s101 [op102] s102 :=
  Cert.certify d s101 op102 hint102 (Eq.refl true)

def hint103 : Cert.Hint := ⟨166, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s103 := Cert.save (Cert.next d s102 op103) hint103
theorem check103 : Cert.Covers d s102 [op103] s103 :=
  Cert.certify d s102 op103 hint103 (Eq.refl true)

def hint104 : Cert.Hint := ⟨167, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s104 := Cert.save (Cert.next d s103 op104) hint104
theorem check104 : Cert.Covers d s103 [op104] s104 :=
  Cert.certify d s103 op104 hint104 (Eq.refl true)

def hint105 : Cert.Hint := ⟨168, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s105 := Cert.save (Cert.next d s104 op105) hint105
theorem check105 : Cert.Covers d s104 [op105] s105 :=
  Cert.certify d s104 op105 hint105 (Eq.refl true)

def hint106 : Cert.Hint := ⟨169, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s106 := Cert.save (Cert.next d s105 op106) hint106
theorem check106 : Cert.Covers d s105 [op106] s106 :=
  Cert.certify d s105 op106 hint106 (Eq.refl true)

def hint107 : Cert.Hint := ⟨170, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s107 := Cert.save (Cert.next d s106 op107) hint107
theorem check107 : Cert.Covers d s106 [op107] s107 :=
  Cert.certify d s106 op107 hint107 (Eq.refl true)

def hint108 : Cert.Hint := ⟨171, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s108 := Cert.save (Cert.next d s107 op108) hint108
theorem check108 : Cert.Covers d s107 [op108] s108 :=
  Cert.certify d s107 op108 hint108 (Eq.refl true)

def hint109 : Cert.Hint := ⟨172, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s109 := Cert.save (Cert.next d s108 op109) hint109
theorem check109 : Cert.Covers d s108 [op109] s109 :=
  Cert.certify d s108 op109 hint109 (Eq.refl true)

def hint110 : Cert.Hint := ⟨173, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s110 := Cert.save (Cert.next d s109 op110) hint110
theorem check110 : Cert.Covers d s109 [op110] s110 :=
  Cert.certify d s109 op110 hint110 (Eq.refl true)

def hint111 : Cert.Hint := ⟨174, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s111 := Cert.save (Cert.next d s110 op111) hint111
theorem check111 : Cert.Covers d s110 [op111] s111 :=
  Cert.certify d s110 op111 hint111 (Eq.refl true)

def hint112 : Cert.Hint := ⟨175, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s112 := Cert.save (Cert.next d s111 op112) hint112
theorem check112 : Cert.Covers d s111 [op112] s112 :=
  Cert.certify d s111 op112 hint112 (Eq.refl true)

def hint113 : Cert.Hint := ⟨176, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s113 := Cert.save (Cert.next d s112 op113) hint113
theorem check113 : Cert.Covers d s112 [op113] s113 :=
  Cert.certify d s112 op113 hint113 (Eq.refl true)

def hint114 : Cert.Hint := ⟨177, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s114 := Cert.save (Cert.next d s113 op114) hint114
theorem check114 : Cert.Covers d s113 [op114] s114 :=
  Cert.certify d s113 op114 hint114 (Eq.refl true)

def hint115 : Cert.Hint := ⟨178, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s115 := Cert.save (Cert.next d s114 op115) hint115
theorem check115 : Cert.Covers d s114 [op115] s115 :=
  Cert.certify d s114 op115 hint115 (Eq.refl true)

def hint116 : Cert.Hint := ⟨179, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s116 := Cert.save (Cert.next d s115 op116) hint116
theorem check116 : Cert.Covers d s115 [op116] s116 :=
  Cert.certify d s115 op116 hint116 (Eq.refl true)

def hint117 : Cert.Hint := ⟨180, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s117 := Cert.save (Cert.next d s116 op117) hint117
theorem check117 : Cert.Covers d s116 [op117] s117 :=
  Cert.certify d s116 op117 hint117 (Eq.refl true)

def hint118 : Cert.Hint := ⟨181, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s118 := Cert.save (Cert.next d s117 op118) hint118
theorem check118 : Cert.Covers d s117 [op118] s118 :=
  Cert.certify d s117 op118 hint118 (Eq.refl true)

def hint119 : Cert.Hint := ⟨182, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s119 := Cert.save (Cert.next d s118 op119) hint119
theorem check119 : Cert.Covers d s118 [op119] s119 :=
  Cert.certify d s118 op119 hint119 (Eq.refl true)

def hint120 : Cert.Hint := ⟨183, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s120 := Cert.save (Cert.next d s119 op120) hint120
theorem check120 : Cert.Covers d s119 [op120] s120 :=
  Cert.certify d s119 op120 hint120 (Eq.refl true)

def hint121 : Cert.Hint := ⟨184, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s121 := Cert.save (Cert.next d s120 op121) hint121
theorem check121 : Cert.Covers d s120 [op121] s121 :=
  Cert.certify d s120 op121 hint121 (Eq.refl true)

def hint122 : Cert.Hint := ⟨185, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s122 := Cert.save (Cert.next d s121 op122) hint122
theorem check122 : Cert.Covers d s121 [op122] s122 :=
  Cert.certify d s121 op122 hint122 (Eq.refl true)

def hint123 : Cert.Hint := ⟨186, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s123 := Cert.save (Cert.next d s122 op123) hint123
theorem check123 : Cert.Covers d s122 [op123] s123 :=
  Cert.certify d s122 op123 hint123 (Eq.refl true)

def hint124 : Cert.Hint := ⟨187, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s124 := Cert.save (Cert.next d s123 op124) hint124
theorem check124 : Cert.Covers d s123 [op124] s124 :=
  Cert.certify d s123 op124 hint124 (Eq.refl true)

def hint125 : Cert.Hint := ⟨188, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s125 := Cert.save (Cert.next d s124 op125) hint125
theorem check125 : Cert.Covers d s124 [op125] s125 :=
  Cert.certify d s124 op125 hint125 (Eq.refl true)

def hint126 : Cert.Hint := ⟨189, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s126 := Cert.save (Cert.next d s125 op126) hint126
theorem check126 : Cert.Covers d s125 [op126] s126 :=
  Cert.certify d s125 op126 hint126 (Eq.refl true)

def hint127 : Cert.Hint := ⟨190, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s127 := Cert.save (Cert.next d s126 op127) hint127
theorem check127 : Cert.Covers d s126 [op127] s127 :=
  Cert.certify d s126 op127 hint127 (Eq.refl true)

def hint128 : Cert.Hint := ⟨191, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s128 := Cert.save (Cert.next d s127 op128) hint128
theorem check128 : Cert.Covers d s127 [op128] s128 :=
  Cert.certify d s127 op128 hint128 (Eq.refl true)

def hint129 : Cert.Hint := ⟨192, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s129 := Cert.save (Cert.next d s128 op129) hint129
theorem check129 : Cert.Covers d s128 [op129] s129 :=
  Cert.certify d s128 op129 hint129 (Eq.refl true)

def hint130 : Cert.Hint := ⟨193, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s130 := Cert.save (Cert.next d s129 op130) hint130
theorem check130 : Cert.Covers d s129 [op130] s130 :=
  Cert.certify d s129 op130 hint130 (Eq.refl true)

def hint131 : Cert.Hint := ⟨194, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s131 := Cert.save (Cert.next d s130 op131) hint131
theorem check131 : Cert.Covers d s130 [op131] s131 :=
  Cert.certify d s130 op131 hint131 (Eq.refl true)

def hint132 : Cert.Hint := ⟨195, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s132 := Cert.save (Cert.next d s131 op132) hint132
theorem check132 : Cert.Covers d s131 [op132] s132 :=
  Cert.certify d s131 op132 hint132 (Eq.refl true)

def hint133 : Cert.Hint := ⟨196, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s133 := Cert.save (Cert.next d s132 op133) hint133
theorem check133 : Cert.Covers d s132 [op133] s133 :=
  Cert.certify d s132 op133 hint133 (Eq.refl true)

def hint134 : Cert.Hint := ⟨197, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s134 := Cert.save (Cert.next d s133 op134) hint134
theorem check134 : Cert.Covers d s133 [op134] s134 :=
  Cert.certify d s133 op134 hint134 (Eq.refl true)

def hint135 : Cert.Hint := ⟨198, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s135 := Cert.save (Cert.next d s134 op135) hint135
theorem check135 : Cert.Covers d s134 [op135] s135 :=
  Cert.certify d s134 op135 hint135 (Eq.refl true)

def hint136 : Cert.Hint := ⟨199, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s136 := Cert.save (Cert.next d s135 op136) hint136
theorem check136 : Cert.Covers d s135 [op136] s136 :=
  Cert.certify d s135 op136 hint136 (Eq.refl true)

def hint137 : Cert.Hint := ⟨200, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s137 := Cert.save (Cert.next d s136 op137) hint137
theorem check137 : Cert.Covers d s136 [op137] s137 :=
  Cert.certify d s136 op137 hint137 (Eq.refl true)

def hint138 : Cert.Hint := ⟨201, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s138 := Cert.save (Cert.next d s137 op138) hint138
theorem check138 : Cert.Covers d s137 [op138] s138 :=
  Cert.certify d s137 op138 hint138 (Eq.refl true)

def hint139 : Cert.Hint := ⟨0, [], false⟩
def s139 := Cert.save (Cert.next d s138 op139) hint139
theorem check139 : Cert.Covers d s138 [op139] s139 :=
  Cert.certify d s138 op139 hint139 (Eq.refl true)

def hint140 : Cert.Hint := ⟨202, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s140 := Cert.save (Cert.next d s139 op140) hint140
theorem check140 : Cert.Covers d s139 [op140] s140 :=
  Cert.certify d s139 op140 hint140 (Eq.refl true)

def hint141 : Cert.Hint := ⟨0, [], false⟩
def s141 := Cert.save (Cert.next d s140 op141) hint141
theorem check141 : Cert.Covers d s140 [op141] s141 :=
  Cert.certify d s140 op141 hint141 (Eq.refl true)

def hint142 : Cert.Hint := ⟨203, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s142 := Cert.save (Cert.next d s141 op142) hint142
theorem check142 : Cert.Covers d s141 [op142] s142 :=
  Cert.certify d s141 op142 hint142 (Eq.refl true)

def hint143 : Cert.Hint := ⟨0, [], false⟩
def s143 := Cert.save (Cert.next d s142 op143) hint143
theorem check143 : Cert.Covers d s142 [op143] s143 :=
  Cert.certify d s142 op143 hint143 (Eq.refl true)

def hint144 : Cert.Hint := ⟨204, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s144 := Cert.save (Cert.next d s143 op144) hint144
theorem check144 : Cert.Covers d s143 [op144] s144 :=
  Cert.certify d s143 op144 hint144 (Eq.refl true)

def hint145 : Cert.Hint := ⟨0, [], false⟩
def s145 := Cert.save (Cert.next d s144 op145) hint145
theorem check145 : Cert.Covers d s144 [op145] s145 :=
  Cert.certify d s144 op145 hint145 (Eq.refl true)

def hint146 : Cert.Hint := ⟨205, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s146 := Cert.save (Cert.next d s145 op146) hint146
theorem check146 : Cert.Covers d s145 [op146] s146 :=
  Cert.certify d s145 op146 hint146 (Eq.refl true)

def hint147 : Cert.Hint := ⟨0, [], false⟩
def s147 := Cert.save (Cert.next d s146 op147) hint147
theorem check147 : Cert.Covers d s146 [op147] s147 :=
  Cert.certify d s146 op147 hint147 (Eq.refl true)

def hint148 : Cert.Hint := ⟨206, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s148 := Cert.save (Cert.next d s147 op148) hint148
theorem check148 : Cert.Covers d s147 [op148] s148 :=
  Cert.certify d s147 op148 hint148 (Eq.refl true)

def hint149 : Cert.Hint := ⟨0, [], false⟩
def s149 := Cert.save (Cert.next d s148 op149) hint149
theorem check149 : Cert.Covers d s148 [op149] s149 :=
  Cert.certify d s148 op149 hint149 (Eq.refl true)

def hint150 : Cert.Hint := ⟨207, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s150 := Cert.save (Cert.next d s149 op150) hint150
theorem check150 : Cert.Covers d s149 [op150] s150 :=
  Cert.certify d s149 op150 hint150 (Eq.refl true)

def hint151 : Cert.Hint := ⟨0, [], false⟩
def s151 := Cert.save (Cert.next d s150 op151) hint151
theorem check151 : Cert.Covers d s150 [op151] s151 :=
  Cert.certify d s150 op151 hint151 (Eq.refl true)

def hint152 : Cert.Hint := ⟨208, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s152 := Cert.save (Cert.next d s151 op152) hint152
theorem check152 : Cert.Covers d s151 [op152] s152 :=
  Cert.certify d s151 op152 hint152 (Eq.refl true)

def hint153 : Cert.Hint := ⟨0, [], false⟩
def s153 := Cert.save (Cert.next d s152 op153) hint153
theorem check153 : Cert.Covers d s152 [op153] s153 :=
  Cert.certify d s152 op153 hint153 (Eq.refl true)

def hint154 : Cert.Hint := ⟨209, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s154 := Cert.save (Cert.next d s153 op154) hint154
theorem check154 : Cert.Covers d s153 [op154] s154 :=
  Cert.certify d s153 op154 hint154 (Eq.refl true)

def hint155 : Cert.Hint := ⟨0, [], false⟩
def s155 := Cert.save (Cert.next d s154 op155) hint155
theorem check155 : Cert.Covers d s154 [op155] s155 :=
  Cert.certify d s154 op155 hint155 (Eq.refl true)

def hint156 : Cert.Hint := ⟨210, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s156 := Cert.save (Cert.next d s155 op156) hint156
theorem check156 : Cert.Covers d s155 [op156] s156 :=
  Cert.certify d s155 op156 hint156 (Eq.refl true)

def hint157 : Cert.Hint := ⟨0, [], false⟩
def s157 := Cert.save (Cert.next d s156 op157) hint157
theorem check157 : Cert.Covers d s156 [op157] s157 :=
  Cert.certify d s156 op157 hint157 (Eq.refl true)

def hint158 : Cert.Hint := ⟨211, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s158 := Cert.save (Cert.next d s157 op158) hint158
theorem check158 : Cert.Covers d s157 [op158] s158 :=
  Cert.certify d s157 op158 hint158 (Eq.refl true)

def hint159 : Cert.Hint := ⟨0, [], false⟩
def s159 := Cert.save (Cert.next d s158 op159) hint159
theorem check159 : Cert.Covers d s158 [op159] s159 :=
  Cert.certify d s158 op159 hint159 (Eq.refl true)

def hint160 : Cert.Hint := ⟨212, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s160 := Cert.save (Cert.next d s159 op160) hint160
theorem check160 : Cert.Covers d s159 [op160] s160 :=
  Cert.certify d s159 op160 hint160 (Eq.refl true)

def hint161 : Cert.Hint := ⟨0, [], false⟩
def s161 := Cert.save (Cert.next d s160 op161) hint161
theorem check161 : Cert.Covers d s160 [op161] s161 :=
  Cert.certify d s160 op161 hint161 (Eq.refl true)

def hint162 : Cert.Hint := ⟨213, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s162 := Cert.save (Cert.next d s161 op162) hint162
theorem check162 : Cert.Covers d s161 [op162] s162 :=
  Cert.certify d s161 op162 hint162 (Eq.refl true)

def hint163 : Cert.Hint := ⟨0, [], false⟩
def s163 := Cert.save (Cert.next d s162 op163) hint163
theorem check163 : Cert.Covers d s162 [op163] s163 :=
  Cert.certify d s162 op163 hint163 (Eq.refl true)

def hint164 : Cert.Hint := ⟨214, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s164 := Cert.save (Cert.next d s163 op164) hint164
theorem check164 : Cert.Covers d s163 [op164] s164 :=
  Cert.certify d s163 op164 hint164 (Eq.refl true)

def hint165 : Cert.Hint := ⟨0, [], false⟩
def s165 := Cert.save (Cert.next d s164 op165) hint165
theorem check165 : Cert.Covers d s164 [op165] s165 :=
  Cert.certify d s164 op165 hint165 (Eq.refl true)

def hint166 : Cert.Hint := ⟨215, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s166 := Cert.save (Cert.next d s165 op166) hint166
theorem check166 : Cert.Covers d s165 [op166] s166 :=
  Cert.certify d s165 op166 hint166 (Eq.refl true)

def hint167 : Cert.Hint := ⟨0, [], false⟩
def s167 := Cert.save (Cert.next d s166 op167) hint167
theorem check167 : Cert.Covers d s166 [op167] s167 :=
  Cert.certify d s166 op167 hint167 (Eq.refl true)

def hint168 : Cert.Hint := ⟨216, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s168 := Cert.save (Cert.next d s167 op168) hint168
theorem check168 : Cert.Covers d s167 [op168] s168 :=
  Cert.certify d s167 op168 hint168 (Eq.refl true)

def hint169 : Cert.Hint := ⟨0, [], false⟩
def s169 := Cert.save (Cert.next d s168 op169) hint169
theorem check169 : Cert.Covers d s168 [op169] s169 :=
  Cert.certify d s168 op169 hint169 (Eq.refl true)

def hint170 : Cert.Hint := ⟨217, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s170 := Cert.save (Cert.next d s169 op170) hint170
theorem check170 : Cert.Covers d s169 [op170] s170 :=
  Cert.certify d s169 op170 hint170 (Eq.refl true)

def hint171 : Cert.Hint := ⟨0, [], false⟩
def s171 := Cert.save (Cert.next d s170 op171) hint171
theorem check171 : Cert.Covers d s170 [op171] s171 :=
  Cert.certify d s170 op171 hint171 (Eq.refl true)

def hint172 : Cert.Hint := ⟨218, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s172 := Cert.save (Cert.next d s171 op172) hint172
theorem check172 : Cert.Covers d s171 [op172] s172 :=
  Cert.certify d s171 op172 hint172 (Eq.refl true)

def hint173 : Cert.Hint := ⟨0, [], false⟩
def s173 := Cert.save (Cert.next d s172 op173) hint173
theorem check173 : Cert.Covers d s172 [op173] s173 :=
  Cert.certify d s172 op173 hint173 (Eq.refl true)

theorem block1 : Cert.Covers d Cert.start [op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, op11, op12, op13, op14, op15, op16, op17, op18, op19, op20, op21, op22, op23, op24] s24 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check1 check2) (Cert.join check3 check4)) (Cert.join (Cert.join check5 check6) (Cert.join check7 check8))) (Cert.join (Cert.join (Cert.join check9 check10) (Cert.join check11 check12)) (Cert.join (Cert.join check13 check14) (Cert.join check15 check16)))) (Cert.join (Cert.join (Cert.join check17 check18) (Cert.join check19 check20)) (Cert.join (Cert.join check21 check22) (Cert.join check23 check24))))

theorem block25 : Cert.Covers d s24 [op25, op26, op27, op28, op29, op30, op31, op32, op33, op34, op35, op36, op37, op38, op39, op40, op41, op42, op43, op44, op45, op46, op47, op48] s48 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check25 check26) (Cert.join check27 check28)) (Cert.join (Cert.join check29 check30) (Cert.join check31 check32))) (Cert.join (Cert.join (Cert.join check33 check34) (Cert.join check35 check36)) (Cert.join (Cert.join check37 check38) (Cert.join check39 check40)))) (Cert.join (Cert.join (Cert.join check41 check42) (Cert.join check43 check44)) (Cert.join (Cert.join check45 check46) (Cert.join check47 check48))))

theorem block49 : Cert.Covers d s48 [op49, op50, op51, op52, op53, op54, op55, op56, op57, op58, op59, op60, op61, op62, op63, op64, op65, op66, op67, op68, op69, op70, op71, op72] s72 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check49 check50) (Cert.join check51 check52)) (Cert.join (Cert.join check53 check54) (Cert.join check55 check56))) (Cert.join (Cert.join (Cert.join check57 check58) (Cert.join check59 check60)) (Cert.join (Cert.join check61 check62) (Cert.join check63 check64)))) (Cert.join (Cert.join (Cert.join check65 check66) (Cert.join check67 check68)) (Cert.join (Cert.join check69 check70) (Cert.join check71 check72))))

theorem block73 : Cert.Covers d s72 [op73, op74, op75, op76, op77, op78, op79, op80, op81, op82, op83, op84, op85, op86, op87, op88, op89, op90, op91, op92, op93, op94, op95, op96] s96 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check73 check74) (Cert.join check75 check76)) (Cert.join (Cert.join check77 check78) (Cert.join check79 check80))) (Cert.join (Cert.join (Cert.join check81 check82) (Cert.join check83 check84)) (Cert.join (Cert.join check85 check86) (Cert.join check87 check88)))) (Cert.join (Cert.join (Cert.join check89 check90) (Cert.join check91 check92)) (Cert.join (Cert.join check93 check94) (Cert.join check95 check96))))

theorem block97 : Cert.Covers d s96 [op97, op98, op99, op100, op101, op102, op103, op104, op105, op106, op107, op108, op109, op110, op111, op112, op113, op114, op115, op116, op117, op118, op119, op120] s120 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check97 check98) (Cert.join check99 check100)) (Cert.join (Cert.join check101 check102) (Cert.join check103 check104))) (Cert.join (Cert.join (Cert.join check105 check106) (Cert.join check107 check108)) (Cert.join (Cert.join check109 check110) (Cert.join check111 check112)))) (Cert.join (Cert.join (Cert.join check113 check114) (Cert.join check115 check116)) (Cert.join (Cert.join check117 check118) (Cert.join check119 check120))))

theorem block121 : Cert.Covers d s120 [op121, op122, op123, op124, op125, op126, op127, op128, op129, op130, op131, op132, op133, op134, op135, op136, op137, op138, op139, op140, op141, op142, op143, op144] s144 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check121 check122) (Cert.join check123 check124)) (Cert.join (Cert.join check125 check126) (Cert.join check127 check128))) (Cert.join (Cert.join (Cert.join check129 check130) (Cert.join check131 check132)) (Cert.join (Cert.join check133 check134) (Cert.join check135 check136)))) (Cert.join (Cert.join (Cert.join check137 check138) (Cert.join check139 check140)) (Cert.join (Cert.join check141 check142) (Cert.join check143 check144))))

theorem block145 : Cert.Covers d s144 [op145, op146, op147, op148, op149, op150, op151, op152, op153, op154, op155, op156, op157, op158, op159, op160, op161, op162, op163, op164, op165, op166, op167, op168] s168 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check145 check146) (Cert.join check147 check148)) (Cert.join (Cert.join check149 check150) (Cert.join check151 check152))) (Cert.join (Cert.join (Cert.join check153 check154) (Cert.join check155 check156)) (Cert.join (Cert.join check157 check158) (Cert.join check159 check160)))) (Cert.join (Cert.join (Cert.join check161 check162) (Cert.join check163 check164)) (Cert.join (Cert.join check165 check166) (Cert.join check167 check168))))

theorem block169 : Cert.Covers d s168 [op169, op170, op171, op172, op173] s173 :=
  (Cert.join (Cert.join (Cert.join check169 check170) (Cert.join check171 check172)) check173)

theorem certified : Cert.Covers d Cert.start d.code s173 :=
  (Cert.join (Cert.join (Cert.join block1 block25) (Cert.join block49 block73)) (Cert.join (Cert.join block97 block121) (Cert.join block145 block169)))

#print axioms certified
end StarkGen.FiatShamir.Discharge.Fixtures.Chain
