import StarkGen.Bytecode.WalkCertificate
import StarkGen.Bytecode.PaymentData

-- make_fixtures.py from range_check, SHA-256 f2cb13f17cc16a34e0af39038b2beab3b0a49d8dd15b66052204bc8fc6a0887d
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge.Fixtures.RangeCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op1 : Instr := .rowsel 2 11
def op2 : Instr := .rowsel 3 0
def op3 : Instr := .rowsel 4 1
def op4 : Instr := .rowsel 5 3
def op5 : Instr := .rowsel 6 4
def op6 : Instr := .rowsel 7 2
def op7 : Instr := .ldcols 8 0 10 0
def op8 : Instr := .ldcols 18 11 13 0
def op9 : Instr := .ldcols 31 27 9 0
def op10 : Instr := .ldcol 40 27 1
def op11 : Instr := .ldcols 41 0 24 0
def op12 : Instr := .ldcols 65 0 24 1
def op13 : Instr := .ldcols 89 24 3 0
def op14 : Instr := .selprod 92 6 4
def op15 : Instr := .selprod 108 2 1
def op16 : Instr := .selprod 110 1 1
def op17 : Instr := .mul 108 108 110
def op18 : Instr := .selprod 109 0 1
def op19 : Instr := .mul 108 108 109
def op20 : Instr := .pos2 109 41 65 41 89 108 92 0
def op21 : Instr := .emit 109
def op22 : Instr := .emit 110
def op23 : Instr := .emit 111
def op24 : Instr := .emit 112
def op25 : Instr := .emit 113
def op26 : Instr := .emit 114
def op27 : Instr := .emit 115
def op28 : Instr := .sum 7 [3, 4, 5, 6, 7]
def op29 : Instr := .mul 7 108 7
def op30 : Instr := .sqsub 41 32
def op31 : Instr := .addc 42 32 2147483645
def op32 : Instr := .mul 41 41 42
def op33 : Instr := .addc 42 32 2147483644
def op34 : Instr := .mul 41 41 42
def op35 : Instr := .addc 42 32 2147483643
def op36 : Instr := .mul 41 41 42
def op37 : Instr := .addc 42 32 2147483642
def op38 : Instr := .mul 41 41 42
def op39 : Instr := .addc 42 32 2147483641
def op40 : Instr := .mul 41 41 42
def op41 : Instr := .addc 42 32 2147483640
def op42 : Instr := .mul 41 41 42
def op43 : Instr := .addc 42 32 2147483639
def op44 : Instr := .mul 41 41 42
def op45 : Instr := .addc 42 32 2147483638
def op46 : Instr := .mul 41 41 42
def op47 : Instr := .addc 42 32 2147483637
def op48 : Instr := .mul 41 41 42
def op49 : Instr := .addc 42 32 2147483636
def op50 : Instr := .mul 41 41 42
def op51 : Instr := .addc 42 32 2147483635
def op52 : Instr := .mul 41 41 42
def op53 : Instr := .addc 42 32 2147483634
def op54 : Instr := .mul 41 41 42
def op55 : Instr := .addc 42 32 2147483633
def op56 : Instr := .mul 41 41 42
def op57 : Instr := .addc 42 32 2147483632
def op58 : Instr := .mul 41 41 42
def op59 : Instr := .sqsub 42 33
def op60 : Instr := .addc 43 33 2147483645
def op61 : Instr := .mul 42 42 43
def op62 : Instr := .addc 43 33 2147483644
def op63 : Instr := .mul 42 42 43
def op64 : Instr := .addc 43 33 2147483643
def op65 : Instr := .mul 42 42 43
def op66 : Instr := .addc 43 33 2147483642
def op67 : Instr := .mul 42 42 43
def op68 : Instr := .addc 43 33 2147483641
def op69 : Instr := .mul 42 42 43
def op70 : Instr := .addc 43 33 2147483640
def op71 : Instr := .mul 42 42 43
def op72 : Instr := .addc 43 33 2147483639
def op73 : Instr := .mul 42 42 43
def op74 : Instr := .addc 43 33 2147483638
def op75 : Instr := .mul 42 42 43
def op76 : Instr := .addc 43 33 2147483637
def op77 : Instr := .mul 42 42 43
def op78 : Instr := .addc 43 33 2147483636
def op79 : Instr := .mul 42 42 43
def op80 : Instr := .addc 43 33 2147483635
def op81 : Instr := .mul 42 42 43
def op82 : Instr := .addc 43 33 2147483634
def op83 : Instr := .mul 42 42 43
def op84 : Instr := .addc 43 33 2147483633
def op85 : Instr := .mul 42 42 43
def op86 : Instr := .addc 43 33 2147483632
def op87 : Instr := .mul 42 42 43
def op88 : Instr := .sqsub 43 34
def op89 : Instr := .addc 44 34 2147483645
def op90 : Instr := .mul 43 43 44
def op91 : Instr := .addc 44 34 2147483644
def op92 : Instr := .mul 43 43 44
def op93 : Instr := .addc 44 34 2147483643
def op94 : Instr := .mul 43 43 44
def op95 : Instr := .addc 44 34 2147483642
def op96 : Instr := .mul 43 43 44
def op97 : Instr := .addc 44 34 2147483641
def op98 : Instr := .mul 43 43 44
def op99 : Instr := .addc 44 34 2147483640
def op100 : Instr := .mul 43 43 44
def op101 : Instr := .addc 44 34 2147483639
def op102 : Instr := .mul 43 43 44
def op103 : Instr := .addc 44 34 2147483638
def op104 : Instr := .mul 43 43 44
def op105 : Instr := .addc 44 34 2147483637
def op106 : Instr := .mul 43 43 44
def op107 : Instr := .addc 44 34 2147483636
def op108 : Instr := .mul 43 43 44
def op109 : Instr := .addc 44 34 2147483635
def op110 : Instr := .mul 43 43 44
def op111 : Instr := .addc 44 34 2147483634
def op112 : Instr := .mul 43 43 44
def op113 : Instr := .addc 44 34 2147483633
def op114 : Instr := .mul 43 43 44
def op115 : Instr := .addc 44 34 2147483632
def op116 : Instr := .mul 43 43 44
def op117 : Instr := .sqsub 44 35
def op118 : Instr := .addc 45 35 2147483645
def op119 : Instr := .mul 44 44 45
def op120 : Instr := .addc 45 35 2147483644
def op121 : Instr := .mul 44 44 45
def op122 : Instr := .addc 45 35 2147483643
def op123 : Instr := .mul 44 44 45
def op124 : Instr := .addc 45 35 2147483642
def op125 : Instr := .mul 44 44 45
def op126 : Instr := .addc 45 35 2147483641
def op127 : Instr := .mul 44 44 45
def op128 : Instr := .addc 45 35 2147483640
def op129 : Instr := .mul 44 44 45
def op130 : Instr := .addc 45 35 2147483639
def op131 : Instr := .mul 44 44 45
def op132 : Instr := .addc 45 35 2147483638
def op133 : Instr := .mul 44 44 45
def op134 : Instr := .addc 45 35 2147483637
def op135 : Instr := .mul 44 44 45
def op136 : Instr := .addc 45 35 2147483636
def op137 : Instr := .mul 44 44 45
def op138 : Instr := .addc 45 35 2147483635
def op139 : Instr := .mul 44 44 45
def op140 : Instr := .addc 45 35 2147483634
def op141 : Instr := .mul 44 44 45
def op142 : Instr := .addc 45 35 2147483633
def op143 : Instr := .mul 44 44 45
def op144 : Instr := .addc 45 35 2147483632
def op145 : Instr := .mul 44 44 45
def op146 : Instr := .pma 41 0 7 41 42 43 44
def op147 : Instr := .ldpub 42 0
def op148 : Instr := .sub 42 8 42
def op149 : Instr := .ldpub 43 1
def op150 : Instr := .sub 43 9 43
def op151 : Instr := .ldpub 44 2
def op152 : Instr := .sub 44 10 44
def op153 : Instr := .ldpub 45 3
def op154 : Instr := .sub 45 11 45
def op155 : Instr := .pma 41 41 2 42 43 44 45
def op156 : Instr := .emit 41
def op157 : Instr := .sqsub 41 36
def op158 : Instr := .addc 42 36 2147483645
def op159 : Instr := .mul 41 41 42
def op160 : Instr := .addc 42 36 2147483644
def op161 : Instr := .mul 41 41 42
def op162 : Instr := .addc 42 36 2147483643
def op163 : Instr := .mul 41 41 42
def op164 : Instr := .addc 42 36 2147483642
def op165 : Instr := .mul 41 41 42
def op166 : Instr := .addc 42 36 2147483641
def op167 : Instr := .mul 41 41 42
def op168 : Instr := .addc 42 36 2147483640
def op169 : Instr := .mul 41 41 42
def op170 : Instr := .addc 42 36 2147483639
def op171 : Instr := .mul 41 41 42
def op172 : Instr := .addc 42 36 2147483638
def op173 : Instr := .mul 41 41 42
def op174 : Instr := .addc 42 36 2147483637
def op175 : Instr := .mul 41 41 42
def op176 : Instr := .addc 42 36 2147483636
def op177 : Instr := .mul 41 41 42
def op178 : Instr := .addc 42 36 2147483635
def op179 : Instr := .mul 41 41 42
def op180 : Instr := .addc 42 36 2147483634
def op181 : Instr := .mul 41 41 42
def op182 : Instr := .addc 42 36 2147483633
def op183 : Instr := .mul 41 41 42
def op184 : Instr := .addc 42 36 2147483632
def op185 : Instr := .mul 41 41 42
def op186 : Instr := .sqsub 42 37
def op187 : Instr := .addc 43 37 2147483645
def op188 : Instr := .mul 42 42 43
def op189 : Instr := .addc 43 37 2147483644
def op190 : Instr := .mul 42 42 43
def op191 : Instr := .addc 43 37 2147483643
def op192 : Instr := .mul 42 42 43
def op193 : Instr := .addc 43 37 2147483642
def op194 : Instr := .mul 42 42 43
def op195 : Instr := .addc 43 37 2147483641
def op196 : Instr := .mul 42 42 43
def op197 : Instr := .addc 43 37 2147483640
def op198 : Instr := .mul 42 42 43
def op199 : Instr := .addc 43 37 2147483639
def op200 : Instr := .mul 42 42 43
def op201 : Instr := .addc 43 37 2147483638
def op202 : Instr := .mul 42 42 43
def op203 : Instr := .addc 43 37 2147483637
def op204 : Instr := .mul 42 42 43
def op205 : Instr := .addc 43 37 2147483636
def op206 : Instr := .mul 42 42 43
def op207 : Instr := .addc 43 37 2147483635
def op208 : Instr := .mul 42 42 43
def op209 : Instr := .addc 43 37 2147483634
def op210 : Instr := .mul 42 42 43
def op211 : Instr := .addc 43 37 2147483633
def op212 : Instr := .mul 42 42 43
def op213 : Instr := .addc 43 37 2147483632
def op214 : Instr := .mul 42 42 43
def op215 : Instr := .sqsub 43 38
def op216 : Instr := .addc 44 38 2147483645
def op217 : Instr := .mul 43 43 44
def op218 : Instr := .addc 44 38 2147483644
def op219 : Instr := .mul 43 43 44
def op220 : Instr := .addc 44 38 2147483643
def op221 : Instr := .mul 43 43 44
def op222 : Instr := .addc 44 38 2147483642
def op223 : Instr := .mul 43 43 44
def op224 : Instr := .addc 44 38 2147483641
def op225 : Instr := .mul 43 43 44
def op226 : Instr := .addc 44 38 2147483640
def op227 : Instr := .mul 43 43 44
def op228 : Instr := .addc 44 38 2147483639
def op229 : Instr := .mul 43 43 44
def op230 : Instr := .addc 44 38 2147483638
def op231 : Instr := .mul 43 43 44
def op232 : Instr := .addc 44 38 2147483637
def op233 : Instr := .mul 43 43 44
def op234 : Instr := .addc 44 38 2147483636
def op235 : Instr := .mul 43 43 44
def op236 : Instr := .addc 44 38 2147483635
def op237 : Instr := .mul 43 43 44
def op238 : Instr := .addc 44 38 2147483634
def op239 : Instr := .mul 43 43 44
def op240 : Instr := .addc 44 38 2147483633
def op241 : Instr := .mul 43 43 44
def op242 : Instr := .addc 44 38 2147483632
def op243 : Instr := .mul 43 43 44
def op244 : Instr := .sqsub 44 39
def op245 : Instr := .addc 45 39 2147483645
def op246 : Instr := .mul 44 44 45
def op247 : Instr := .addc 45 39 2147483644
def op248 : Instr := .mul 44 44 45
def op249 : Instr := .pma 41 0 7 41 42 43 44
def op250 : Instr := .ldpub 42 4
def op251 : Instr := .sub 42 12 42
def op252 : Instr := .ldpub 43 5
def op253 : Instr := .sub 43 13 43
def op254 : Instr := .ldpub 44 6
def op255 : Instr := .sub 44 14 44
def op256 : Instr := .ldpub 45 7
def op257 : Instr := .sub 45 15 45
def op258 : Instr := .pma 41 41 2 42 43 44 45
def op259 : Instr := .emit 41
def op260 : Instr := .lanes 41 [(39, SRef.const 268435456, Gate.always), (38, SRef.const 16777216, Gate.always), (37, SRef.const 1048576, Gate.always), (36, SRef.const 65536, Gate.always), (35, SRef.const 4096, Gate.always), (34, SRef.const 256, Gate.always), (33, SRef.const 16, Gate.always), (32, SRef.const 1, Gate.always)]
def op261 : Instr := .sub 41 31 41
def op262 : Instr := .mul 7 7 41
def op263 : Instr := .ldpub 41 8
def op264 : Instr := .sub 41 16 41
def op265 : Instr := .ldpub 42 9
def op266 : Instr := .sub 42 17 42
def op267 : Instr := .pma 2 7 2 41 42 0 0
def op268 : Instr := .emit 2
def op269 : Instr := .sub 2 31 8
def op270 : Instr := .ldpub 7 10
def op271 : Instr := .sub 8 31 7
def op272 : Instr := .sub 9 40 8
def op273 : Instr := .pma 2 0 3 2 9 18 19
def op274 : Instr := .ldpub 9 11
def op275 : Instr := .sum 7 [31, 40, 7]
def op276 : Instr := .sub 7 7 9
def op277 : Instr := .fma 2 4 7 2
def op278 : Instr := .fma 2 5 8 2
def op279 : Instr := .sub 4 31 9
def op280 : Instr := .fma 2 6 4 2
def op281 : Instr := .emit 2
def op282 : Instr := .addc 2 21 1018213042
def op283 : Instr := .addc 4 22 2147483636
def op284 : Instr := .pma 2 0 3 20 2 4 23
def op285 : Instr := .emit 2
def op286 : Instr := .pma 2 0 3 24 25 26 27
def op287 : Instr := .emit 2
def op288 : Instr := .pma 2 0 3 28 29 30 0
def op289 : Instr := .emit 2

def d : Description where
  poseidon := some Payment.params
  shape := { n := 10, nBase := 36, nC2 := 2, nC1 := 1, openings := [Opening.identity, Opening.successor], tau := [0, 1, 2, 3, 4] }
  protocol := { logBlowup := 14, queries := 19, queryBlocks := 8, queryDraws := 64, oodPoints := 2, oodMaxAttempts := 16, sumcheckDegree := 28, preC2 := 4, postC2 := 12, zk := true, maskCol := 38, zc := 5, thetaIndex := 4, foldLogArity := [2, 2], lanes := 14, helpers := 0, links := 0, linkDegree := 0 }
  pubs := [PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base, PubType.base]
  consts := []
  rowSets := []
  tables := []
  nRegs := 116
  version := 2
  masked := true
  interval := true
  active := [(0, 922)]
  lanesOk := true
  domains := { seed := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 67, 73, 82, 67, 85, 73, 84, 58, 83, 69, 69, 68], opening := [65, 83, 80, 73, 83, 45, 83, 84, 65, 82, 75, 58, 67, 73, 82, 67, 85, 73, 84, 58, 79, 80, 69, 78, 73, 78, 71], variant := 1 }
  slotNodes := (336, 336, 300)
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
    op171, op172, op173, op174, op175, op176, op177, op178, op179, op180,
    op181, op182, op183, op184, op185, op186, op187, op188, op189, op190,
    op191, op192, op193, op194, op195, op196, op197, op198, op199, op200,
    op201, op202, op203, op204, op205, op206, op207, op208, op209, op210,
    op211, op212, op213, op214, op215, op216, op217, op218, op219, op220,
    op221, op222, op223, op224, op225, op226, op227, op228, op229, op230,
    op231, op232, op233, op234, op235, op236, op237, op238, op239, op240,
    op241, op242, op243, op244, op245, op246, op247, op248, op249, op250,
    op251, op252, op253, op254, op255, op256, op257, op258, op259, op260,
    op261, op262, op263, op264, op265, op266, op267, op268, op269, op270,
    op271, op272, op273, op274, op275, op276, op277, op278, op279, op280,
    op281, op282, op283, op284, op285, op286, op287, op288, op289]

def hint1 : Cert.Hint := ⟨2, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s1 := Cert.save (Cert.next d Cert.start op1) hint1
theorem check1 : Cert.Covers d Cert.start [op1] s1 :=
  Cert.certify d Cert.start op1 hint1 (Eq.refl true)

def hint2 : Cert.Hint := ⟨3, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s2 := Cert.save (Cert.next d s1 op2) hint2
theorem check2 : Cert.Covers d s1 [op2] s2 :=
  Cert.certify d s1 op2 hint2 (Eq.refl true)

def hint3 : Cert.Hint := ⟨4, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s3 := Cert.save (Cert.next d s2 op3) hint3
theorem check3 : Cert.Covers d s2 [op3] s3 :=
  Cert.certify d s2 op3 hint3 (Eq.refl true)

def hint4 : Cert.Hint := ⟨5, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s4 := Cert.save (Cert.next d s3 op4) hint4
theorem check4 : Cert.Covers d s3 [op4] s4 :=
  Cert.certify d s3 op4 hint4 (Eq.refl true)

def hint5 : Cert.Hint := ⟨6, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s5 := Cert.save (Cert.next d s4 op5) hint5
theorem check5 : Cert.Covers d s4 [op5] s5 :=
  Cert.certify d s4 op5 hint5 (Eq.refl true)

def hint6 : Cert.Hint := ⟨7, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s6 := Cert.save (Cert.next d s5 op6) hint6
theorem check6 : Cert.Covers d s5 [op6] s6 :=
  Cert.certify d s5 op6 hint6 (Eq.refl true)

def hint7 : Cert.Hint := ⟨8, List.replicate 10 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s7 := Cert.save (Cert.next d s6 op7) hint7
theorem check7 : Cert.Covers d s6 [op7] s7 :=
  Cert.certify d s6 op7 hint7 (Eq.refl true)

def hint8 : Cert.Hint := ⟨18, List.replicate 13 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s8 := Cert.save (Cert.next d s7 op8) hint8
theorem check8 : Cert.Covers d s7 [op8] s8 :=
  Cert.certify d s7 op8 hint8 (Eq.refl true)

def hint9 : Cert.Hint := ⟨31, List.replicate 9 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s9 := Cert.save (Cert.next d s8 op9) hint9
theorem check9 : Cert.Covers d s8 [op9] s9 :=
  Cert.certify d s8 op9 hint9 (Eq.refl true)

def hint10 : Cert.Hint := ⟨40, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], false⟩
def s10 := Cert.save (Cert.next d s9 op10) hint10
theorem check10 : Cert.Covers d s9 [op10] s10 :=
  Cert.certify d s9 op10 hint10 (Eq.refl true)

def hint11 : Cert.Hint := ⟨41, List.replicate 24 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s11 := Cert.save (Cert.next d s10 op11) hint11
theorem check11 : Cert.Covers d s10 [op11] s11 :=
  Cert.certify d s10 op11 hint11 (Eq.refl true)

def hint12 : Cert.Hint := ⟨65, List.replicate 24 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], false⟩
def s12 := Cert.save (Cert.next d s11 op12) hint12
theorem check12 : Cert.Covers d s11 [op12] s12 :=
  Cert.certify d s11 op12 hint12 (Eq.refl true)

def hint13 : Cert.Hint := ⟨89, List.replicate 3 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], false⟩
def s13 := Cert.save (Cert.next d s12 op13) hint13
theorem check13 : Cert.Covers d s12 [op13] s13 :=
  Cert.certify d s12 op13 hint13 (Eq.refl true)

-- selprod block
def hint14 : Cert.Hint := ⟨92, List.replicate 16 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], false⟩
def s14 := Cert.save (Cert.next d s13 op14) hint14
theorem check14 : Cert.Covers d s13 [op14] s14 :=
  Cert.certify d s13 op14 hint14 (Eq.refl true)

-- selprod block
def hint15 : Cert.Hint := ⟨108, List.replicate 2 [0, 0, 1, 0, 0, 0, 0, 0, 0, 0], false⟩
def s15 := Cert.save (Cert.next d s14 op15) hint15
theorem check15 : Cert.Covers d s14 [op15] s15 :=
  Cert.certify d s14 op15 hint15 (Eq.refl true)

-- selprod block
def hint16 : Cert.Hint := ⟨110, List.replicate 2 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], false⟩
def s16 := Cert.save (Cert.next d s15 op16) hint16
theorem check16 : Cert.Covers d s15 [op16] s16 :=
  Cert.certify d s15 op16 hint16 (Eq.refl true)

def hint17 : Cert.Hint := ⟨108, [[0, 1, 1, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s17 := Cert.save (Cert.next d s16 op17) hint17
theorem check17 : Cert.Covers d s16 [op17] s17 :=
  Cert.certify d s16 op17 hint17 (Eq.refl true)

-- selprod block
def hint18 : Cert.Hint := ⟨109, List.replicate 2 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], false⟩
def s18 := Cert.save (Cert.next d s17 op18) hint18
theorem check18 : Cert.Covers d s17 [op18] s18 :=
  Cert.certify d s17 op18 hint18 (Eq.refl true)

def hint19 : Cert.Hint := ⟨108, [[1, 1, 1, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s19 := Cert.save (Cert.next d s18 op19) hint19
theorem check19 : Cert.Covers d s18 [op19] s19 :=
  Cert.certify d s18 op19 hint19 (Eq.refl true)

-- pos2 block
def hint20 : Cert.Hint := ⟨109, [[26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [26, 26, 26, 25, 25, 25, 26, 26, 26, 26], [6, 6, 6, 5, 5, 5, 6, 6, 6, 6]], true⟩
def s20 := Cert.save (Cert.next d s19 op20) hint20
theorem check20 : Cert.Covers d s19 [op20] s20 :=
  Cert.certify d s19 op20 hint20 (Eq.refl true)

def hint21 : Cert.Hint := ⟨0, [], false⟩
def s21 := Cert.save (Cert.next d s20 op21) hint21
theorem check21 : Cert.Covers d s20 [op21] s21 :=
  Cert.certify d s20 op21 hint21 (Eq.refl true)

def hint22 : Cert.Hint := ⟨0, [], false⟩
def s22 := Cert.save (Cert.next d s21 op22) hint22
theorem check22 : Cert.Covers d s21 [op22] s22 :=
  Cert.certify d s21 op22 hint22 (Eq.refl true)

def hint23 : Cert.Hint := ⟨0, [], false⟩
def s23 := Cert.save (Cert.next d s22 op23) hint23
theorem check23 : Cert.Covers d s22 [op23] s23 :=
  Cert.certify d s22 op23 hint23 (Eq.refl true)

def hint24 : Cert.Hint := ⟨0, [], false⟩
def s24 := Cert.save (Cert.next d s23 op24) hint24
theorem check24 : Cert.Covers d s23 [op24] s24 :=
  Cert.certify d s23 op24 hint24 (Eq.refl true)

def hint25 : Cert.Hint := ⟨0, [], false⟩
def s25 := Cert.save (Cert.next d s24 op25) hint25
theorem check25 : Cert.Covers d s24 [op25] s25 :=
  Cert.certify d s24 op25 hint25 (Eq.refl true)

def hint26 : Cert.Hint := ⟨0, [], false⟩
def s26 := Cert.save (Cert.next d s25 op26) hint26
theorem check26 : Cert.Covers d s25 [op26] s26 :=
  Cert.certify d s25 op26 hint26 (Eq.refl true)

def hint27 : Cert.Hint := ⟨0, [], false⟩
def s27 := Cert.save (Cert.next d s26 op27) hint27
theorem check27 : Cert.Covers d s26 [op27] s27 :=
  Cert.certify d s26 op27 hint27 (Eq.refl true)

def hint28 : Cert.Hint := ⟨7, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s28 := Cert.save (Cert.next d s27 op28) hint28
theorem check28 : Cert.Covers d s27 [op28] s28 :=
  Cert.certify d s27 op28 hint28 (Eq.refl true)

def hint29 : Cert.Hint := ⟨7, [[2, 2, 2, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s29 := Cert.save (Cert.next d s28 op29) hint29
theorem check29 : Cert.Covers d s28 [op29] s29 :=
  Cert.certify d s28 op29 hint29 (Eq.refl true)

def hint30 : Cert.Hint := ⟨41, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s30 := Cert.save (Cert.next d s29 op30) hint30
theorem check30 : Cert.Covers d s29 [op30] s30 :=
  Cert.certify d s29 op30 hint30 (Eq.refl true)

def hint31 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s31 := Cert.save (Cert.next d s30 op31) hint31
theorem check31 : Cert.Covers d s30 [op31] s31 :=
  Cert.certify d s30 op31 hint31 (Eq.refl true)

def hint32 : Cert.Hint := ⟨41, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s32 := Cert.save (Cert.next d s31 op32) hint32
theorem check32 : Cert.Covers d s31 [op32] s32 :=
  Cert.certify d s31 op32 hint32 (Eq.refl true)

def hint33 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s33 := Cert.save (Cert.next d s32 op33) hint33
theorem check33 : Cert.Covers d s32 [op33] s33 :=
  Cert.certify d s32 op33 hint33 (Eq.refl true)

def hint34 : Cert.Hint := ⟨41, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s34 := Cert.save (Cert.next d s33 op34) hint34
theorem check34 : Cert.Covers d s33 [op34] s34 :=
  Cert.certify d s33 op34 hint34 (Eq.refl true)

def hint35 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s35 := Cert.save (Cert.next d s34 op35) hint35
theorem check35 : Cert.Covers d s34 [op35] s35 :=
  Cert.certify d s34 op35 hint35 (Eq.refl true)

def hint36 : Cert.Hint := ⟨41, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s36 := Cert.save (Cert.next d s35 op36) hint36
theorem check36 : Cert.Covers d s35 [op36] s36 :=
  Cert.certify d s35 op36 hint36 (Eq.refl true)

def hint37 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s37 := Cert.save (Cert.next d s36 op37) hint37
theorem check37 : Cert.Covers d s36 [op37] s37 :=
  Cert.certify d s36 op37 hint37 (Eq.refl true)

def hint38 : Cert.Hint := ⟨41, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s38 := Cert.save (Cert.next d s37 op38) hint38
theorem check38 : Cert.Covers d s37 [op38] s38 :=
  Cert.certify d s37 op38 hint38 (Eq.refl true)

def hint39 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s39 := Cert.save (Cert.next d s38 op39) hint39
theorem check39 : Cert.Covers d s38 [op39] s39 :=
  Cert.certify d s38 op39 hint39 (Eq.refl true)

def hint40 : Cert.Hint := ⟨41, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s40 := Cert.save (Cert.next d s39 op40) hint40
theorem check40 : Cert.Covers d s39 [op40] s40 :=
  Cert.certify d s39 op40 hint40 (Eq.refl true)

def hint41 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s41 := Cert.save (Cert.next d s40 op41) hint41
theorem check41 : Cert.Covers d s40 [op41] s41 :=
  Cert.certify d s40 op41 hint41 (Eq.refl true)

def hint42 : Cert.Hint := ⟨41, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s42 := Cert.save (Cert.next d s41 op42) hint42
theorem check42 : Cert.Covers d s41 [op42] s42 :=
  Cert.certify d s41 op42 hint42 (Eq.refl true)

def hint43 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s43 := Cert.save (Cert.next d s42 op43) hint43
theorem check43 : Cert.Covers d s42 [op43] s43 :=
  Cert.certify d s42 op43 hint43 (Eq.refl true)

def hint44 : Cert.Hint := ⟨41, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s44 := Cert.save (Cert.next d s43 op44) hint44
theorem check44 : Cert.Covers d s43 [op44] s44 :=
  Cert.certify d s43 op44 hint44 (Eq.refl true)

def hint45 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s45 := Cert.save (Cert.next d s44 op45) hint45
theorem check45 : Cert.Covers d s44 [op45] s45 :=
  Cert.certify d s44 op45 hint45 (Eq.refl true)

def hint46 : Cert.Hint := ⟨41, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s46 := Cert.save (Cert.next d s45 op46) hint46
theorem check46 : Cert.Covers d s45 [op46] s46 :=
  Cert.certify d s45 op46 hint46 (Eq.refl true)

def hint47 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s47 := Cert.save (Cert.next d s46 op47) hint47
theorem check47 : Cert.Covers d s46 [op47] s47 :=
  Cert.certify d s46 op47 hint47 (Eq.refl true)

def hint48 : Cert.Hint := ⟨41, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s48 := Cert.save (Cert.next d s47 op48) hint48
theorem check48 : Cert.Covers d s47 [op48] s48 :=
  Cert.certify d s47 op48 hint48 (Eq.refl true)

def hint49 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s49 := Cert.save (Cert.next d s48 op49) hint49
theorem check49 : Cert.Covers d s48 [op49] s49 :=
  Cert.certify d s48 op49 hint49 (Eq.refl true)

def hint50 : Cert.Hint := ⟨41, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s50 := Cert.save (Cert.next d s49 op50) hint50
theorem check50 : Cert.Covers d s49 [op50] s50 :=
  Cert.certify d s49 op50 hint50 (Eq.refl true)

def hint51 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s51 := Cert.save (Cert.next d s50 op51) hint51
theorem check51 : Cert.Covers d s50 [op51] s51 :=
  Cert.certify d s50 op51 hint51 (Eq.refl true)

def hint52 : Cert.Hint := ⟨41, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s52 := Cert.save (Cert.next d s51 op52) hint52
theorem check52 : Cert.Covers d s51 [op52] s52 :=
  Cert.certify d s51 op52 hint52 (Eq.refl true)

def hint53 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s53 := Cert.save (Cert.next d s52 op53) hint53
theorem check53 : Cert.Covers d s52 [op53] s53 :=
  Cert.certify d s52 op53 hint53 (Eq.refl true)

def hint54 : Cert.Hint := ⟨41, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s54 := Cert.save (Cert.next d s53 op54) hint54
theorem check54 : Cert.Covers d s53 [op54] s54 :=
  Cert.certify d s53 op54 hint54 (Eq.refl true)

def hint55 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s55 := Cert.save (Cert.next d s54 op55) hint55
theorem check55 : Cert.Covers d s54 [op55] s55 :=
  Cert.certify d s54 op55 hint55 (Eq.refl true)

def hint56 : Cert.Hint := ⟨41, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s56 := Cert.save (Cert.next d s55 op56) hint56
theorem check56 : Cert.Covers d s55 [op56] s56 :=
  Cert.certify d s55 op56 hint56 (Eq.refl true)

def hint57 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s57 := Cert.save (Cert.next d s56 op57) hint57
theorem check57 : Cert.Covers d s56 [op57] s57 :=
  Cert.certify d s56 op57 hint57 (Eq.refl true)

def hint58 : Cert.Hint := ⟨41, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s58 := Cert.save (Cert.next d s57 op58) hint58
theorem check58 : Cert.Covers d s57 [op58] s58 :=
  Cert.certify d s57 op58 hint58 (Eq.refl true)

def hint59 : Cert.Hint := ⟨42, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s59 := Cert.save (Cert.next d s58 op59) hint59
theorem check59 : Cert.Covers d s58 [op59] s59 :=
  Cert.certify d s58 op59 hint59 (Eq.refl true)

def hint60 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s60 := Cert.save (Cert.next d s59 op60) hint60
theorem check60 : Cert.Covers d s59 [op60] s60 :=
  Cert.certify d s59 op60 hint60 (Eq.refl true)

def hint61 : Cert.Hint := ⟨42, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s61 := Cert.save (Cert.next d s60 op61) hint61
theorem check61 : Cert.Covers d s60 [op61] s61 :=
  Cert.certify d s60 op61 hint61 (Eq.refl true)

def hint62 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s62 := Cert.save (Cert.next d s61 op62) hint62
theorem check62 : Cert.Covers d s61 [op62] s62 :=
  Cert.certify d s61 op62 hint62 (Eq.refl true)

def hint63 : Cert.Hint := ⟨42, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s63 := Cert.save (Cert.next d s62 op63) hint63
theorem check63 : Cert.Covers d s62 [op63] s63 :=
  Cert.certify d s62 op63 hint63 (Eq.refl true)

def hint64 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s64 := Cert.save (Cert.next d s63 op64) hint64
theorem check64 : Cert.Covers d s63 [op64] s64 :=
  Cert.certify d s63 op64 hint64 (Eq.refl true)

def hint65 : Cert.Hint := ⟨42, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s65 := Cert.save (Cert.next d s64 op65) hint65
theorem check65 : Cert.Covers d s64 [op65] s65 :=
  Cert.certify d s64 op65 hint65 (Eq.refl true)

def hint66 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s66 := Cert.save (Cert.next d s65 op66) hint66
theorem check66 : Cert.Covers d s65 [op66] s66 :=
  Cert.certify d s65 op66 hint66 (Eq.refl true)

def hint67 : Cert.Hint := ⟨42, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s67 := Cert.save (Cert.next d s66 op67) hint67
theorem check67 : Cert.Covers d s66 [op67] s67 :=
  Cert.certify d s66 op67 hint67 (Eq.refl true)

def hint68 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s68 := Cert.save (Cert.next d s67 op68) hint68
theorem check68 : Cert.Covers d s67 [op68] s68 :=
  Cert.certify d s67 op68 hint68 (Eq.refl true)

def hint69 : Cert.Hint := ⟨42, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s69 := Cert.save (Cert.next d s68 op69) hint69
theorem check69 : Cert.Covers d s68 [op69] s69 :=
  Cert.certify d s68 op69 hint69 (Eq.refl true)

def hint70 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s70 := Cert.save (Cert.next d s69 op70) hint70
theorem check70 : Cert.Covers d s69 [op70] s70 :=
  Cert.certify d s69 op70 hint70 (Eq.refl true)

def hint71 : Cert.Hint := ⟨42, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s71 := Cert.save (Cert.next d s70 op71) hint71
theorem check71 : Cert.Covers d s70 [op71] s71 :=
  Cert.certify d s70 op71 hint71 (Eq.refl true)

def hint72 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s72 := Cert.save (Cert.next d s71 op72) hint72
theorem check72 : Cert.Covers d s71 [op72] s72 :=
  Cert.certify d s71 op72 hint72 (Eq.refl true)

def hint73 : Cert.Hint := ⟨42, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s73 := Cert.save (Cert.next d s72 op73) hint73
theorem check73 : Cert.Covers d s72 [op73] s73 :=
  Cert.certify d s72 op73 hint73 (Eq.refl true)

def hint74 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s74 := Cert.save (Cert.next d s73 op74) hint74
theorem check74 : Cert.Covers d s73 [op74] s74 :=
  Cert.certify d s73 op74 hint74 (Eq.refl true)

def hint75 : Cert.Hint := ⟨42, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s75 := Cert.save (Cert.next d s74 op75) hint75
theorem check75 : Cert.Covers d s74 [op75] s75 :=
  Cert.certify d s74 op75 hint75 (Eq.refl true)

def hint76 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s76 := Cert.save (Cert.next d s75 op76) hint76
theorem check76 : Cert.Covers d s75 [op76] s76 :=
  Cert.certify d s75 op76 hint76 (Eq.refl true)

def hint77 : Cert.Hint := ⟨42, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s77 := Cert.save (Cert.next d s76 op77) hint77
theorem check77 : Cert.Covers d s76 [op77] s77 :=
  Cert.certify d s76 op77 hint77 (Eq.refl true)

def hint78 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s78 := Cert.save (Cert.next d s77 op78) hint78
theorem check78 : Cert.Covers d s77 [op78] s78 :=
  Cert.certify d s77 op78 hint78 (Eq.refl true)

def hint79 : Cert.Hint := ⟨42, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s79 := Cert.save (Cert.next d s78 op79) hint79
theorem check79 : Cert.Covers d s78 [op79] s79 :=
  Cert.certify d s78 op79 hint79 (Eq.refl true)

def hint80 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s80 := Cert.save (Cert.next d s79 op80) hint80
theorem check80 : Cert.Covers d s79 [op80] s80 :=
  Cert.certify d s79 op80 hint80 (Eq.refl true)

def hint81 : Cert.Hint := ⟨42, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s81 := Cert.save (Cert.next d s80 op81) hint81
theorem check81 : Cert.Covers d s80 [op81] s81 :=
  Cert.certify d s80 op81 hint81 (Eq.refl true)

def hint82 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s82 := Cert.save (Cert.next d s81 op82) hint82
theorem check82 : Cert.Covers d s81 [op82] s82 :=
  Cert.certify d s81 op82 hint82 (Eq.refl true)

def hint83 : Cert.Hint := ⟨42, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s83 := Cert.save (Cert.next d s82 op83) hint83
theorem check83 : Cert.Covers d s82 [op83] s83 :=
  Cert.certify d s82 op83 hint83 (Eq.refl true)

def hint84 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s84 := Cert.save (Cert.next d s83 op84) hint84
theorem check84 : Cert.Covers d s83 [op84] s84 :=
  Cert.certify d s83 op84 hint84 (Eq.refl true)

def hint85 : Cert.Hint := ⟨42, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s85 := Cert.save (Cert.next d s84 op85) hint85
theorem check85 : Cert.Covers d s84 [op85] s85 :=
  Cert.certify d s84 op85 hint85 (Eq.refl true)

def hint86 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s86 := Cert.save (Cert.next d s85 op86) hint86
theorem check86 : Cert.Covers d s85 [op86] s86 :=
  Cert.certify d s85 op86 hint86 (Eq.refl true)

def hint87 : Cert.Hint := ⟨42, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s87 := Cert.save (Cert.next d s86 op87) hint87
theorem check87 : Cert.Covers d s86 [op87] s87 :=
  Cert.certify d s86 op87 hint87 (Eq.refl true)

def hint88 : Cert.Hint := ⟨43, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s88 := Cert.save (Cert.next d s87 op88) hint88
theorem check88 : Cert.Covers d s87 [op88] s88 :=
  Cert.certify d s87 op88 hint88 (Eq.refl true)

def hint89 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s89 := Cert.save (Cert.next d s88 op89) hint89
theorem check89 : Cert.Covers d s88 [op89] s89 :=
  Cert.certify d s88 op89 hint89 (Eq.refl true)

def hint90 : Cert.Hint := ⟨43, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s90 := Cert.save (Cert.next d s89 op90) hint90
theorem check90 : Cert.Covers d s89 [op90] s90 :=
  Cert.certify d s89 op90 hint90 (Eq.refl true)

def hint91 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s91 := Cert.save (Cert.next d s90 op91) hint91
theorem check91 : Cert.Covers d s90 [op91] s91 :=
  Cert.certify d s90 op91 hint91 (Eq.refl true)

def hint92 : Cert.Hint := ⟨43, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s92 := Cert.save (Cert.next d s91 op92) hint92
theorem check92 : Cert.Covers d s91 [op92] s92 :=
  Cert.certify d s91 op92 hint92 (Eq.refl true)

def hint93 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s93 := Cert.save (Cert.next d s92 op93) hint93
theorem check93 : Cert.Covers d s92 [op93] s93 :=
  Cert.certify d s92 op93 hint93 (Eq.refl true)

def hint94 : Cert.Hint := ⟨43, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s94 := Cert.save (Cert.next d s93 op94) hint94
theorem check94 : Cert.Covers d s93 [op94] s94 :=
  Cert.certify d s93 op94 hint94 (Eq.refl true)

def hint95 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s95 := Cert.save (Cert.next d s94 op95) hint95
theorem check95 : Cert.Covers d s94 [op95] s95 :=
  Cert.certify d s94 op95 hint95 (Eq.refl true)

def hint96 : Cert.Hint := ⟨43, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s96 := Cert.save (Cert.next d s95 op96) hint96
theorem check96 : Cert.Covers d s95 [op96] s96 :=
  Cert.certify d s95 op96 hint96 (Eq.refl true)

def hint97 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s97 := Cert.save (Cert.next d s96 op97) hint97
theorem check97 : Cert.Covers d s96 [op97] s97 :=
  Cert.certify d s96 op97 hint97 (Eq.refl true)

def hint98 : Cert.Hint := ⟨43, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s98 := Cert.save (Cert.next d s97 op98) hint98
theorem check98 : Cert.Covers d s97 [op98] s98 :=
  Cert.certify d s97 op98 hint98 (Eq.refl true)

def hint99 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s99 := Cert.save (Cert.next d s98 op99) hint99
theorem check99 : Cert.Covers d s98 [op99] s99 :=
  Cert.certify d s98 op99 hint99 (Eq.refl true)

def hint100 : Cert.Hint := ⟨43, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s100 := Cert.save (Cert.next d s99 op100) hint100
theorem check100 : Cert.Covers d s99 [op100] s100 :=
  Cert.certify d s99 op100 hint100 (Eq.refl true)

def hint101 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s101 := Cert.save (Cert.next d s100 op101) hint101
theorem check101 : Cert.Covers d s100 [op101] s101 :=
  Cert.certify d s100 op101 hint101 (Eq.refl true)

def hint102 : Cert.Hint := ⟨43, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s102 := Cert.save (Cert.next d s101 op102) hint102
theorem check102 : Cert.Covers d s101 [op102] s102 :=
  Cert.certify d s101 op102 hint102 (Eq.refl true)

def hint103 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s103 := Cert.save (Cert.next d s102 op103) hint103
theorem check103 : Cert.Covers d s102 [op103] s103 :=
  Cert.certify d s102 op103 hint103 (Eq.refl true)

def hint104 : Cert.Hint := ⟨43, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s104 := Cert.save (Cert.next d s103 op104) hint104
theorem check104 : Cert.Covers d s103 [op104] s104 :=
  Cert.certify d s103 op104 hint104 (Eq.refl true)

def hint105 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s105 := Cert.save (Cert.next d s104 op105) hint105
theorem check105 : Cert.Covers d s104 [op105] s105 :=
  Cert.certify d s104 op105 hint105 (Eq.refl true)

def hint106 : Cert.Hint := ⟨43, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s106 := Cert.save (Cert.next d s105 op106) hint106
theorem check106 : Cert.Covers d s105 [op106] s106 :=
  Cert.certify d s105 op106 hint106 (Eq.refl true)

def hint107 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s107 := Cert.save (Cert.next d s106 op107) hint107
theorem check107 : Cert.Covers d s106 [op107] s107 :=
  Cert.certify d s106 op107 hint107 (Eq.refl true)

def hint108 : Cert.Hint := ⟨43, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s108 := Cert.save (Cert.next d s107 op108) hint108
theorem check108 : Cert.Covers d s107 [op108] s108 :=
  Cert.certify d s107 op108 hint108 (Eq.refl true)

def hint109 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s109 := Cert.save (Cert.next d s108 op109) hint109
theorem check109 : Cert.Covers d s108 [op109] s109 :=
  Cert.certify d s108 op109 hint109 (Eq.refl true)

def hint110 : Cert.Hint := ⟨43, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s110 := Cert.save (Cert.next d s109 op110) hint110
theorem check110 : Cert.Covers d s109 [op110] s110 :=
  Cert.certify d s109 op110 hint110 (Eq.refl true)

def hint111 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s111 := Cert.save (Cert.next d s110 op111) hint111
theorem check111 : Cert.Covers d s110 [op111] s111 :=
  Cert.certify d s110 op111 hint111 (Eq.refl true)

def hint112 : Cert.Hint := ⟨43, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s112 := Cert.save (Cert.next d s111 op112) hint112
theorem check112 : Cert.Covers d s111 [op112] s112 :=
  Cert.certify d s111 op112 hint112 (Eq.refl true)

def hint113 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s113 := Cert.save (Cert.next d s112 op113) hint113
theorem check113 : Cert.Covers d s112 [op113] s113 :=
  Cert.certify d s112 op113 hint113 (Eq.refl true)

def hint114 : Cert.Hint := ⟨43, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s114 := Cert.save (Cert.next d s113 op114) hint114
theorem check114 : Cert.Covers d s113 [op114] s114 :=
  Cert.certify d s113 op114 hint114 (Eq.refl true)

def hint115 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s115 := Cert.save (Cert.next d s114 op115) hint115
theorem check115 : Cert.Covers d s114 [op115] s115 :=
  Cert.certify d s114 op115 hint115 (Eq.refl true)

def hint116 : Cert.Hint := ⟨43, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s116 := Cert.save (Cert.next d s115 op116) hint116
theorem check116 : Cert.Covers d s115 [op116] s116 :=
  Cert.certify d s115 op116 hint116 (Eq.refl true)

def hint117 : Cert.Hint := ⟨44, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s117 := Cert.save (Cert.next d s116 op117) hint117
theorem check117 : Cert.Covers d s116 [op117] s117 :=
  Cert.certify d s116 op117 hint117 (Eq.refl true)

def hint118 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s118 := Cert.save (Cert.next d s117 op118) hint118
theorem check118 : Cert.Covers d s117 [op118] s118 :=
  Cert.certify d s117 op118 hint118 (Eq.refl true)

def hint119 : Cert.Hint := ⟨44, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s119 := Cert.save (Cert.next d s118 op119) hint119
theorem check119 : Cert.Covers d s118 [op119] s119 :=
  Cert.certify d s118 op119 hint119 (Eq.refl true)

def hint120 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s120 := Cert.save (Cert.next d s119 op120) hint120
theorem check120 : Cert.Covers d s119 [op120] s120 :=
  Cert.certify d s119 op120 hint120 (Eq.refl true)

def hint121 : Cert.Hint := ⟨44, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s121 := Cert.save (Cert.next d s120 op121) hint121
theorem check121 : Cert.Covers d s120 [op121] s121 :=
  Cert.certify d s120 op121 hint121 (Eq.refl true)

def hint122 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s122 := Cert.save (Cert.next d s121 op122) hint122
theorem check122 : Cert.Covers d s121 [op122] s122 :=
  Cert.certify d s121 op122 hint122 (Eq.refl true)

def hint123 : Cert.Hint := ⟨44, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s123 := Cert.save (Cert.next d s122 op123) hint123
theorem check123 : Cert.Covers d s122 [op123] s123 :=
  Cert.certify d s122 op123 hint123 (Eq.refl true)

def hint124 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s124 := Cert.save (Cert.next d s123 op124) hint124
theorem check124 : Cert.Covers d s123 [op124] s124 :=
  Cert.certify d s123 op124 hint124 (Eq.refl true)

def hint125 : Cert.Hint := ⟨44, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s125 := Cert.save (Cert.next d s124 op125) hint125
theorem check125 : Cert.Covers d s124 [op125] s125 :=
  Cert.certify d s124 op125 hint125 (Eq.refl true)

def hint126 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s126 := Cert.save (Cert.next d s125 op126) hint126
theorem check126 : Cert.Covers d s125 [op126] s126 :=
  Cert.certify d s125 op126 hint126 (Eq.refl true)

def hint127 : Cert.Hint := ⟨44, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s127 := Cert.save (Cert.next d s126 op127) hint127
theorem check127 : Cert.Covers d s126 [op127] s127 :=
  Cert.certify d s126 op127 hint127 (Eq.refl true)

def hint128 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s128 := Cert.save (Cert.next d s127 op128) hint128
theorem check128 : Cert.Covers d s127 [op128] s128 :=
  Cert.certify d s127 op128 hint128 (Eq.refl true)

def hint129 : Cert.Hint := ⟨44, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s129 := Cert.save (Cert.next d s128 op129) hint129
theorem check129 : Cert.Covers d s128 [op129] s129 :=
  Cert.certify d s128 op129 hint129 (Eq.refl true)

def hint130 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s130 := Cert.save (Cert.next d s129 op130) hint130
theorem check130 : Cert.Covers d s129 [op130] s130 :=
  Cert.certify d s129 op130 hint130 (Eq.refl true)

def hint131 : Cert.Hint := ⟨44, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s131 := Cert.save (Cert.next d s130 op131) hint131
theorem check131 : Cert.Covers d s130 [op131] s131 :=
  Cert.certify d s130 op131 hint131 (Eq.refl true)

def hint132 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s132 := Cert.save (Cert.next d s131 op132) hint132
theorem check132 : Cert.Covers d s131 [op132] s132 :=
  Cert.certify d s131 op132 hint132 (Eq.refl true)

def hint133 : Cert.Hint := ⟨44, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s133 := Cert.save (Cert.next d s132 op133) hint133
theorem check133 : Cert.Covers d s132 [op133] s133 :=
  Cert.certify d s132 op133 hint133 (Eq.refl true)

def hint134 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s134 := Cert.save (Cert.next d s133 op134) hint134
theorem check134 : Cert.Covers d s133 [op134] s134 :=
  Cert.certify d s133 op134 hint134 (Eq.refl true)

def hint135 : Cert.Hint := ⟨44, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s135 := Cert.save (Cert.next d s134 op135) hint135
theorem check135 : Cert.Covers d s134 [op135] s135 :=
  Cert.certify d s134 op135 hint135 (Eq.refl true)

def hint136 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s136 := Cert.save (Cert.next d s135 op136) hint136
theorem check136 : Cert.Covers d s135 [op136] s136 :=
  Cert.certify d s135 op136 hint136 (Eq.refl true)

def hint137 : Cert.Hint := ⟨44, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s137 := Cert.save (Cert.next d s136 op137) hint137
theorem check137 : Cert.Covers d s136 [op137] s137 :=
  Cert.certify d s136 op137 hint137 (Eq.refl true)

def hint138 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s138 := Cert.save (Cert.next d s137 op138) hint138
theorem check138 : Cert.Covers d s137 [op138] s138 :=
  Cert.certify d s137 op138 hint138 (Eq.refl true)

def hint139 : Cert.Hint := ⟨44, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s139 := Cert.save (Cert.next d s138 op139) hint139
theorem check139 : Cert.Covers d s138 [op139] s139 :=
  Cert.certify d s138 op139 hint139 (Eq.refl true)

def hint140 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s140 := Cert.save (Cert.next d s139 op140) hint140
theorem check140 : Cert.Covers d s139 [op140] s140 :=
  Cert.certify d s139 op140 hint140 (Eq.refl true)

def hint141 : Cert.Hint := ⟨44, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s141 := Cert.save (Cert.next d s140 op141) hint141
theorem check141 : Cert.Covers d s140 [op141] s141 :=
  Cert.certify d s140 op141 hint141 (Eq.refl true)

def hint142 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s142 := Cert.save (Cert.next d s141 op142) hint142
theorem check142 : Cert.Covers d s141 [op142] s142 :=
  Cert.certify d s141 op142 hint142 (Eq.refl true)

def hint143 : Cert.Hint := ⟨44, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s143 := Cert.save (Cert.next d s142 op143) hint143
theorem check143 : Cert.Covers d s142 [op143] s143 :=
  Cert.certify d s142 op143 hint143 (Eq.refl true)

def hint144 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s144 := Cert.save (Cert.next d s143 op144) hint144
theorem check144 : Cert.Covers d s143 [op144] s144 :=
  Cert.certify d s143 op144 hint144 (Eq.refl true)

def hint145 : Cert.Hint := ⟨44, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s145 := Cert.save (Cert.next d s144 op145) hint145
theorem check145 : Cert.Covers d s144 [op145] s145 :=
  Cert.certify d s144 op145 hint145 (Eq.refl true)

def hint146 : Cert.Hint := ⟨41, [[18, 18, 18, 17, 17, 17, 17, 17, 17, 17]], true⟩
def s146 := Cert.save (Cert.next d s145 op146) hint146
theorem check146 : Cert.Covers d s145 [op146] s146 :=
  Cert.certify d s145 op146 hint146 (Eq.refl true)

def hint147 : Cert.Hint := ⟨42, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s147 := Cert.save (Cert.next d s146 op147) hint147
theorem check147 : Cert.Covers d s146 [op147] s147 :=
  Cert.certify d s146 op147 hint147 (Eq.refl true)

def hint148 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s148 := Cert.save (Cert.next d s147 op148) hint148
theorem check148 : Cert.Covers d s147 [op148] s148 :=
  Cert.certify d s147 op148 hint148 (Eq.refl true)

def hint149 : Cert.Hint := ⟨43, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s149 := Cert.save (Cert.next d s148 op149) hint149
theorem check149 : Cert.Covers d s148 [op149] s149 :=
  Cert.certify d s148 op149 hint149 (Eq.refl true)

def hint150 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s150 := Cert.save (Cert.next d s149 op150) hint150
theorem check150 : Cert.Covers d s149 [op150] s150 :=
  Cert.certify d s149 op150 hint150 (Eq.refl true)

def hint151 : Cert.Hint := ⟨44, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s151 := Cert.save (Cert.next d s150 op151) hint151
theorem check151 : Cert.Covers d s150 [op151] s151 :=
  Cert.certify d s150 op151 hint151 (Eq.refl true)

def hint152 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s152 := Cert.save (Cert.next d s151 op152) hint152
theorem check152 : Cert.Covers d s151 [op152] s152 :=
  Cert.certify d s151 op152 hint152 (Eq.refl true)

def hint153 : Cert.Hint := ⟨45, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s153 := Cert.save (Cert.next d s152 op153) hint153
theorem check153 : Cert.Covers d s152 [op153] s153 :=
  Cert.certify d s152 op153 hint153 (Eq.refl true)

def hint154 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s154 := Cert.save (Cert.next d s153 op154) hint154
theorem check154 : Cert.Covers d s153 [op154] s154 :=
  Cert.certify d s153 op154 hint154 (Eq.refl true)

def hint155 : Cert.Hint := ⟨41, [[18, 18, 18, 17, 17, 17, 17, 17, 17, 17]], true⟩
def s155 := Cert.save (Cert.next d s154 op155) hint155
theorem check155 : Cert.Covers d s154 [op155] s155 :=
  Cert.certify d s154 op155 hint155 (Eq.refl true)

def hint156 : Cert.Hint := ⟨0, [], false⟩
def s156 := Cert.save (Cert.next d s155 op156) hint156
theorem check156 : Cert.Covers d s155 [op156] s156 :=
  Cert.certify d s155 op156 hint156 (Eq.refl true)

def hint157 : Cert.Hint := ⟨41, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s157 := Cert.save (Cert.next d s156 op157) hint157
theorem check157 : Cert.Covers d s156 [op157] s157 :=
  Cert.certify d s156 op157 hint157 (Eq.refl true)

def hint158 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s158 := Cert.save (Cert.next d s157 op158) hint158
theorem check158 : Cert.Covers d s157 [op158] s158 :=
  Cert.certify d s157 op158 hint158 (Eq.refl true)

def hint159 : Cert.Hint := ⟨41, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s159 := Cert.save (Cert.next d s158 op159) hint159
theorem check159 : Cert.Covers d s158 [op159] s159 :=
  Cert.certify d s158 op159 hint159 (Eq.refl true)

def hint160 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s160 := Cert.save (Cert.next d s159 op160) hint160
theorem check160 : Cert.Covers d s159 [op160] s160 :=
  Cert.certify d s159 op160 hint160 (Eq.refl true)

def hint161 : Cert.Hint := ⟨41, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s161 := Cert.save (Cert.next d s160 op161) hint161
theorem check161 : Cert.Covers d s160 [op161] s161 :=
  Cert.certify d s160 op161 hint161 (Eq.refl true)

def hint162 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s162 := Cert.save (Cert.next d s161 op162) hint162
theorem check162 : Cert.Covers d s161 [op162] s162 :=
  Cert.certify d s161 op162 hint162 (Eq.refl true)

def hint163 : Cert.Hint := ⟨41, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s163 := Cert.save (Cert.next d s162 op163) hint163
theorem check163 : Cert.Covers d s162 [op163] s163 :=
  Cert.certify d s162 op163 hint163 (Eq.refl true)

def hint164 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s164 := Cert.save (Cert.next d s163 op164) hint164
theorem check164 : Cert.Covers d s163 [op164] s164 :=
  Cert.certify d s163 op164 hint164 (Eq.refl true)

def hint165 : Cert.Hint := ⟨41, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s165 := Cert.save (Cert.next d s164 op165) hint165
theorem check165 : Cert.Covers d s164 [op165] s165 :=
  Cert.certify d s164 op165 hint165 (Eq.refl true)

def hint166 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s166 := Cert.save (Cert.next d s165 op166) hint166
theorem check166 : Cert.Covers d s165 [op166] s166 :=
  Cert.certify d s165 op166 hint166 (Eq.refl true)

def hint167 : Cert.Hint := ⟨41, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s167 := Cert.save (Cert.next d s166 op167) hint167
theorem check167 : Cert.Covers d s166 [op167] s167 :=
  Cert.certify d s166 op167 hint167 (Eq.refl true)

def hint168 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s168 := Cert.save (Cert.next d s167 op168) hint168
theorem check168 : Cert.Covers d s167 [op168] s168 :=
  Cert.certify d s167 op168 hint168 (Eq.refl true)

def hint169 : Cert.Hint := ⟨41, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s169 := Cert.save (Cert.next d s168 op169) hint169
theorem check169 : Cert.Covers d s168 [op169] s169 :=
  Cert.certify d s168 op169 hint169 (Eq.refl true)

def hint170 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s170 := Cert.save (Cert.next d s169 op170) hint170
theorem check170 : Cert.Covers d s169 [op170] s170 :=
  Cert.certify d s169 op170 hint170 (Eq.refl true)

def hint171 : Cert.Hint := ⟨41, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s171 := Cert.save (Cert.next d s170 op171) hint171
theorem check171 : Cert.Covers d s170 [op171] s171 :=
  Cert.certify d s170 op171 hint171 (Eq.refl true)

def hint172 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s172 := Cert.save (Cert.next d s171 op172) hint172
theorem check172 : Cert.Covers d s171 [op172] s172 :=
  Cert.certify d s171 op172 hint172 (Eq.refl true)

def hint173 : Cert.Hint := ⟨41, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s173 := Cert.save (Cert.next d s172 op173) hint173
theorem check173 : Cert.Covers d s172 [op173] s173 :=
  Cert.certify d s172 op173 hint173 (Eq.refl true)

def hint174 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s174 := Cert.save (Cert.next d s173 op174) hint174
theorem check174 : Cert.Covers d s173 [op174] s174 :=
  Cert.certify d s173 op174 hint174 (Eq.refl true)

def hint175 : Cert.Hint := ⟨41, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s175 := Cert.save (Cert.next d s174 op175) hint175
theorem check175 : Cert.Covers d s174 [op175] s175 :=
  Cert.certify d s174 op175 hint175 (Eq.refl true)

def hint176 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s176 := Cert.save (Cert.next d s175 op176) hint176
theorem check176 : Cert.Covers d s175 [op176] s176 :=
  Cert.certify d s175 op176 hint176 (Eq.refl true)

def hint177 : Cert.Hint := ⟨41, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s177 := Cert.save (Cert.next d s176 op177) hint177
theorem check177 : Cert.Covers d s176 [op177] s177 :=
  Cert.certify d s176 op177 hint177 (Eq.refl true)

def hint178 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s178 := Cert.save (Cert.next d s177 op178) hint178
theorem check178 : Cert.Covers d s177 [op178] s178 :=
  Cert.certify d s177 op178 hint178 (Eq.refl true)

def hint179 : Cert.Hint := ⟨41, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s179 := Cert.save (Cert.next d s178 op179) hint179
theorem check179 : Cert.Covers d s178 [op179] s179 :=
  Cert.certify d s178 op179 hint179 (Eq.refl true)

def hint180 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s180 := Cert.save (Cert.next d s179 op180) hint180
theorem check180 : Cert.Covers d s179 [op180] s180 :=
  Cert.certify d s179 op180 hint180 (Eq.refl true)

def hint181 : Cert.Hint := ⟨41, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s181 := Cert.save (Cert.next d s180 op181) hint181
theorem check181 : Cert.Covers d s180 [op181] s181 :=
  Cert.certify d s180 op181 hint181 (Eq.refl true)

def hint182 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s182 := Cert.save (Cert.next d s181 op182) hint182
theorem check182 : Cert.Covers d s181 [op182] s182 :=
  Cert.certify d s181 op182 hint182 (Eq.refl true)

def hint183 : Cert.Hint := ⟨41, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s183 := Cert.save (Cert.next d s182 op183) hint183
theorem check183 : Cert.Covers d s182 [op183] s183 :=
  Cert.certify d s182 op183 hint183 (Eq.refl true)

def hint184 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s184 := Cert.save (Cert.next d s183 op184) hint184
theorem check184 : Cert.Covers d s183 [op184] s184 :=
  Cert.certify d s183 op184 hint184 (Eq.refl true)

def hint185 : Cert.Hint := ⟨41, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s185 := Cert.save (Cert.next d s184 op185) hint185
theorem check185 : Cert.Covers d s184 [op185] s185 :=
  Cert.certify d s184 op185 hint185 (Eq.refl true)

def hint186 : Cert.Hint := ⟨42, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s186 := Cert.save (Cert.next d s185 op186) hint186
theorem check186 : Cert.Covers d s185 [op186] s186 :=
  Cert.certify d s185 op186 hint186 (Eq.refl true)

def hint187 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s187 := Cert.save (Cert.next d s186 op187) hint187
theorem check187 : Cert.Covers d s186 [op187] s187 :=
  Cert.certify d s186 op187 hint187 (Eq.refl true)

def hint188 : Cert.Hint := ⟨42, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s188 := Cert.save (Cert.next d s187 op188) hint188
theorem check188 : Cert.Covers d s187 [op188] s188 :=
  Cert.certify d s187 op188 hint188 (Eq.refl true)

def hint189 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s189 := Cert.save (Cert.next d s188 op189) hint189
theorem check189 : Cert.Covers d s188 [op189] s189 :=
  Cert.certify d s188 op189 hint189 (Eq.refl true)

def hint190 : Cert.Hint := ⟨42, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s190 := Cert.save (Cert.next d s189 op190) hint190
theorem check190 : Cert.Covers d s189 [op190] s190 :=
  Cert.certify d s189 op190 hint190 (Eq.refl true)

def hint191 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s191 := Cert.save (Cert.next d s190 op191) hint191
theorem check191 : Cert.Covers d s190 [op191] s191 :=
  Cert.certify d s190 op191 hint191 (Eq.refl true)

def hint192 : Cert.Hint := ⟨42, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s192 := Cert.save (Cert.next d s191 op192) hint192
theorem check192 : Cert.Covers d s191 [op192] s192 :=
  Cert.certify d s191 op192 hint192 (Eq.refl true)

def hint193 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s193 := Cert.save (Cert.next d s192 op193) hint193
theorem check193 : Cert.Covers d s192 [op193] s193 :=
  Cert.certify d s192 op193 hint193 (Eq.refl true)

def hint194 : Cert.Hint := ⟨42, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s194 := Cert.save (Cert.next d s193 op194) hint194
theorem check194 : Cert.Covers d s193 [op194] s194 :=
  Cert.certify d s193 op194 hint194 (Eq.refl true)

def hint195 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s195 := Cert.save (Cert.next d s194 op195) hint195
theorem check195 : Cert.Covers d s194 [op195] s195 :=
  Cert.certify d s194 op195 hint195 (Eq.refl true)

def hint196 : Cert.Hint := ⟨42, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s196 := Cert.save (Cert.next d s195 op196) hint196
theorem check196 : Cert.Covers d s195 [op196] s196 :=
  Cert.certify d s195 op196 hint196 (Eq.refl true)

def hint197 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s197 := Cert.save (Cert.next d s196 op197) hint197
theorem check197 : Cert.Covers d s196 [op197] s197 :=
  Cert.certify d s196 op197 hint197 (Eq.refl true)

def hint198 : Cert.Hint := ⟨42, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s198 := Cert.save (Cert.next d s197 op198) hint198
theorem check198 : Cert.Covers d s197 [op198] s198 :=
  Cert.certify d s197 op198 hint198 (Eq.refl true)

def hint199 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s199 := Cert.save (Cert.next d s198 op199) hint199
theorem check199 : Cert.Covers d s198 [op199] s199 :=
  Cert.certify d s198 op199 hint199 (Eq.refl true)

def hint200 : Cert.Hint := ⟨42, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s200 := Cert.save (Cert.next d s199 op200) hint200
theorem check200 : Cert.Covers d s199 [op200] s200 :=
  Cert.certify d s199 op200 hint200 (Eq.refl true)

def hint201 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s201 := Cert.save (Cert.next d s200 op201) hint201
theorem check201 : Cert.Covers d s200 [op201] s201 :=
  Cert.certify d s200 op201 hint201 (Eq.refl true)

def hint202 : Cert.Hint := ⟨42, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s202 := Cert.save (Cert.next d s201 op202) hint202
theorem check202 : Cert.Covers d s201 [op202] s202 :=
  Cert.certify d s201 op202 hint202 (Eq.refl true)

def hint203 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s203 := Cert.save (Cert.next d s202 op203) hint203
theorem check203 : Cert.Covers d s202 [op203] s203 :=
  Cert.certify d s202 op203 hint203 (Eq.refl true)

def hint204 : Cert.Hint := ⟨42, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s204 := Cert.save (Cert.next d s203 op204) hint204
theorem check204 : Cert.Covers d s203 [op204] s204 :=
  Cert.certify d s203 op204 hint204 (Eq.refl true)

def hint205 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s205 := Cert.save (Cert.next d s204 op205) hint205
theorem check205 : Cert.Covers d s204 [op205] s205 :=
  Cert.certify d s204 op205 hint205 (Eq.refl true)

def hint206 : Cert.Hint := ⟨42, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s206 := Cert.save (Cert.next d s205 op206) hint206
theorem check206 : Cert.Covers d s205 [op206] s206 :=
  Cert.certify d s205 op206 hint206 (Eq.refl true)

def hint207 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s207 := Cert.save (Cert.next d s206 op207) hint207
theorem check207 : Cert.Covers d s206 [op207] s207 :=
  Cert.certify d s206 op207 hint207 (Eq.refl true)

def hint208 : Cert.Hint := ⟨42, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s208 := Cert.save (Cert.next d s207 op208) hint208
theorem check208 : Cert.Covers d s207 [op208] s208 :=
  Cert.certify d s207 op208 hint208 (Eq.refl true)

def hint209 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s209 := Cert.save (Cert.next d s208 op209) hint209
theorem check209 : Cert.Covers d s208 [op209] s209 :=
  Cert.certify d s208 op209 hint209 (Eq.refl true)

def hint210 : Cert.Hint := ⟨42, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s210 := Cert.save (Cert.next d s209 op210) hint210
theorem check210 : Cert.Covers d s209 [op210] s210 :=
  Cert.certify d s209 op210 hint210 (Eq.refl true)

def hint211 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s211 := Cert.save (Cert.next d s210 op211) hint211
theorem check211 : Cert.Covers d s210 [op211] s211 :=
  Cert.certify d s210 op211 hint211 (Eq.refl true)

def hint212 : Cert.Hint := ⟨42, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s212 := Cert.save (Cert.next d s211 op212) hint212
theorem check212 : Cert.Covers d s211 [op212] s212 :=
  Cert.certify d s211 op212 hint212 (Eq.refl true)

def hint213 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s213 := Cert.save (Cert.next d s212 op213) hint213
theorem check213 : Cert.Covers d s212 [op213] s213 :=
  Cert.certify d s212 op213 hint213 (Eq.refl true)

def hint214 : Cert.Hint := ⟨42, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s214 := Cert.save (Cert.next d s213 op214) hint214
theorem check214 : Cert.Covers d s213 [op214] s214 :=
  Cert.certify d s213 op214 hint214 (Eq.refl true)

def hint215 : Cert.Hint := ⟨43, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s215 := Cert.save (Cert.next d s214 op215) hint215
theorem check215 : Cert.Covers d s214 [op215] s215 :=
  Cert.certify d s214 op215 hint215 (Eq.refl true)

def hint216 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s216 := Cert.save (Cert.next d s215 op216) hint216
theorem check216 : Cert.Covers d s215 [op216] s216 :=
  Cert.certify d s215 op216 hint216 (Eq.refl true)

def hint217 : Cert.Hint := ⟨43, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s217 := Cert.save (Cert.next d s216 op217) hint217
theorem check217 : Cert.Covers d s216 [op217] s217 :=
  Cert.certify d s216 op217 hint217 (Eq.refl true)

def hint218 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s218 := Cert.save (Cert.next d s217 op218) hint218
theorem check218 : Cert.Covers d s217 [op218] s218 :=
  Cert.certify d s217 op218 hint218 (Eq.refl true)

def hint219 : Cert.Hint := ⟨43, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s219 := Cert.save (Cert.next d s218 op219) hint219
theorem check219 : Cert.Covers d s218 [op219] s219 :=
  Cert.certify d s218 op219 hint219 (Eq.refl true)

def hint220 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s220 := Cert.save (Cert.next d s219 op220) hint220
theorem check220 : Cert.Covers d s219 [op220] s220 :=
  Cert.certify d s219 op220 hint220 (Eq.refl true)

def hint221 : Cert.Hint := ⟨43, [[5, 5, 5, 5, 5, 5, 5, 5, 5, 5]], true⟩
def s221 := Cert.save (Cert.next d s220 op221) hint221
theorem check221 : Cert.Covers d s220 [op221] s221 :=
  Cert.certify d s220 op221 hint221 (Eq.refl true)

def hint222 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s222 := Cert.save (Cert.next d s221 op222) hint222
theorem check222 : Cert.Covers d s221 [op222] s222 :=
  Cert.certify d s221 op222 hint222 (Eq.refl true)

def hint223 : Cert.Hint := ⟨43, [[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]], true⟩
def s223 := Cert.save (Cert.next d s222 op223) hint223
theorem check223 : Cert.Covers d s222 [op223] s223 :=
  Cert.certify d s222 op223 hint223 (Eq.refl true)

def hint224 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s224 := Cert.save (Cert.next d s223 op224) hint224
theorem check224 : Cert.Covers d s223 [op224] s224 :=
  Cert.certify d s223 op224 hint224 (Eq.refl true)

def hint225 : Cert.Hint := ⟨43, [[7, 7, 7, 7, 7, 7, 7, 7, 7, 7]], true⟩
def s225 := Cert.save (Cert.next d s224 op225) hint225
theorem check225 : Cert.Covers d s224 [op225] s225 :=
  Cert.certify d s224 op225 hint225 (Eq.refl true)

def hint226 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s226 := Cert.save (Cert.next d s225 op226) hint226
theorem check226 : Cert.Covers d s225 [op226] s226 :=
  Cert.certify d s225 op226 hint226 (Eq.refl true)

def hint227 : Cert.Hint := ⟨43, [[8, 8, 8, 8, 8, 8, 8, 8, 8, 8]], true⟩
def s227 := Cert.save (Cert.next d s226 op227) hint227
theorem check227 : Cert.Covers d s226 [op227] s227 :=
  Cert.certify d s226 op227 hint227 (Eq.refl true)

def hint228 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s228 := Cert.save (Cert.next d s227 op228) hint228
theorem check228 : Cert.Covers d s227 [op228] s228 :=
  Cert.certify d s227 op228 hint228 (Eq.refl true)

def hint229 : Cert.Hint := ⟨43, [[9, 9, 9, 9, 9, 9, 9, 9, 9, 9]], true⟩
def s229 := Cert.save (Cert.next d s228 op229) hint229
theorem check229 : Cert.Covers d s228 [op229] s229 :=
  Cert.certify d s228 op229 hint229 (Eq.refl true)

def hint230 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s230 := Cert.save (Cert.next d s229 op230) hint230
theorem check230 : Cert.Covers d s229 [op230] s230 :=
  Cert.certify d s229 op230 hint230 (Eq.refl true)

def hint231 : Cert.Hint := ⟨43, [[10, 10, 10, 10, 10, 10, 10, 10, 10, 10]], true⟩
def s231 := Cert.save (Cert.next d s230 op231) hint231
theorem check231 : Cert.Covers d s230 [op231] s231 :=
  Cert.certify d s230 op231 hint231 (Eq.refl true)

def hint232 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s232 := Cert.save (Cert.next d s231 op232) hint232
theorem check232 : Cert.Covers d s231 [op232] s232 :=
  Cert.certify d s231 op232 hint232 (Eq.refl true)

def hint233 : Cert.Hint := ⟨43, [[11, 11, 11, 11, 11, 11, 11, 11, 11, 11]], true⟩
def s233 := Cert.save (Cert.next d s232 op233) hint233
theorem check233 : Cert.Covers d s232 [op233] s233 :=
  Cert.certify d s232 op233 hint233 (Eq.refl true)

def hint234 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s234 := Cert.save (Cert.next d s233 op234) hint234
theorem check234 : Cert.Covers d s233 [op234] s234 :=
  Cert.certify d s233 op234 hint234 (Eq.refl true)

def hint235 : Cert.Hint := ⟨43, [[12, 12, 12, 12, 12, 12, 12, 12, 12, 12]], true⟩
def s235 := Cert.save (Cert.next d s234 op235) hint235
theorem check235 : Cert.Covers d s234 [op235] s235 :=
  Cert.certify d s234 op235 hint235 (Eq.refl true)

def hint236 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s236 := Cert.save (Cert.next d s235 op236) hint236
theorem check236 : Cert.Covers d s235 [op236] s236 :=
  Cert.certify d s235 op236 hint236 (Eq.refl true)

def hint237 : Cert.Hint := ⟨43, [[13, 13, 13, 13, 13, 13, 13, 13, 13, 13]], true⟩
def s237 := Cert.save (Cert.next d s236 op237) hint237
theorem check237 : Cert.Covers d s236 [op237] s237 :=
  Cert.certify d s236 op237 hint237 (Eq.refl true)

def hint238 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s238 := Cert.save (Cert.next d s237 op238) hint238
theorem check238 : Cert.Covers d s237 [op238] s238 :=
  Cert.certify d s237 op238 hint238 (Eq.refl true)

def hint239 : Cert.Hint := ⟨43, [[14, 14, 14, 14, 14, 14, 14, 14, 14, 14]], true⟩
def s239 := Cert.save (Cert.next d s238 op239) hint239
theorem check239 : Cert.Covers d s238 [op239] s239 :=
  Cert.certify d s238 op239 hint239 (Eq.refl true)

def hint240 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s240 := Cert.save (Cert.next d s239 op240) hint240
theorem check240 : Cert.Covers d s239 [op240] s240 :=
  Cert.certify d s239 op240 hint240 (Eq.refl true)

def hint241 : Cert.Hint := ⟨43, [[15, 15, 15, 15, 15, 15, 15, 15, 15, 15]], true⟩
def s241 := Cert.save (Cert.next d s240 op241) hint241
theorem check241 : Cert.Covers d s240 [op241] s241 :=
  Cert.certify d s240 op241 hint241 (Eq.refl true)

def hint242 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s242 := Cert.save (Cert.next d s241 op242) hint242
theorem check242 : Cert.Covers d s241 [op242] s242 :=
  Cert.certify d s241 op242 hint242 (Eq.refl true)

def hint243 : Cert.Hint := ⟨43, [[16, 16, 16, 16, 16, 16, 16, 16, 16, 16]], true⟩
def s243 := Cert.save (Cert.next d s242 op243) hint243
theorem check243 : Cert.Covers d s242 [op243] s243 :=
  Cert.certify d s242 op243 hint243 (Eq.refl true)

def hint244 : Cert.Hint := ⟨44, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s244 := Cert.save (Cert.next d s243 op244) hint244
theorem check244 : Cert.Covers d s243 [op244] s244 :=
  Cert.certify d s243 op244 hint244 (Eq.refl true)

def hint245 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s245 := Cert.save (Cert.next d s244 op245) hint245
theorem check245 : Cert.Covers d s244 [op245] s245 :=
  Cert.certify d s244 op245 hint245 (Eq.refl true)

def hint246 : Cert.Hint := ⟨44, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s246 := Cert.save (Cert.next d s245 op246) hint246
theorem check246 : Cert.Covers d s245 [op246] s246 :=
  Cert.certify d s245 op246 hint246 (Eq.refl true)

def hint247 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s247 := Cert.save (Cert.next d s246 op247) hint247
theorem check247 : Cert.Covers d s246 [op247] s247 :=
  Cert.certify d s246 op247 hint247 (Eq.refl true)

def hint248 : Cert.Hint := ⟨44, [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4]], true⟩
def s248 := Cert.save (Cert.next d s247 op248) hint248
theorem check248 : Cert.Covers d s247 [op248] s248 :=
  Cert.certify d s247 op248 hint248 (Eq.refl true)

def hint249 : Cert.Hint := ⟨41, [[18, 18, 18, 17, 17, 17, 17, 17, 17, 17]], true⟩
def s249 := Cert.save (Cert.next d s248 op249) hint249
theorem check249 : Cert.Covers d s248 [op249] s249 :=
  Cert.certify d s248 op249 hint249 (Eq.refl true)

def hint250 : Cert.Hint := ⟨42, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s250 := Cert.save (Cert.next d s249 op250) hint250
theorem check250 : Cert.Covers d s249 [op250] s250 :=
  Cert.certify d s249 op250 hint250 (Eq.refl true)

def hint251 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s251 := Cert.save (Cert.next d s250 op251) hint251
theorem check251 : Cert.Covers d s250 [op251] s251 :=
  Cert.certify d s250 op251 hint251 (Eq.refl true)

def hint252 : Cert.Hint := ⟨43, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s252 := Cert.save (Cert.next d s251 op252) hint252
theorem check252 : Cert.Covers d s251 [op252] s252 :=
  Cert.certify d s251 op252 hint252 (Eq.refl true)

def hint253 : Cert.Hint := ⟨43, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s253 := Cert.save (Cert.next d s252 op253) hint253
theorem check253 : Cert.Covers d s252 [op253] s253 :=
  Cert.certify d s252 op253 hint253 (Eq.refl true)

def hint254 : Cert.Hint := ⟨44, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s254 := Cert.save (Cert.next d s253 op254) hint254
theorem check254 : Cert.Covers d s253 [op254] s254 :=
  Cert.certify d s253 op254 hint254 (Eq.refl true)

def hint255 : Cert.Hint := ⟨44, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s255 := Cert.save (Cert.next d s254 op255) hint255
theorem check255 : Cert.Covers d s254 [op255] s255 :=
  Cert.certify d s254 op255 hint255 (Eq.refl true)

def hint256 : Cert.Hint := ⟨45, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s256 := Cert.save (Cert.next d s255 op256) hint256
theorem check256 : Cert.Covers d s255 [op256] s256 :=
  Cert.certify d s255 op256 hint256 (Eq.refl true)

def hint257 : Cert.Hint := ⟨45, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s257 := Cert.save (Cert.next d s256 op257) hint257
theorem check257 : Cert.Covers d s256 [op257] s257 :=
  Cert.certify d s256 op257 hint257 (Eq.refl true)

def hint258 : Cert.Hint := ⟨41, [[18, 18, 18, 17, 17, 17, 17, 17, 17, 17]], true⟩
def s258 := Cert.save (Cert.next d s257 op258) hint258
theorem check258 : Cert.Covers d s257 [op258] s258 :=
  Cert.certify d s257 op258 hint258 (Eq.refl true)

def hint259 : Cert.Hint := ⟨0, [], false⟩
def s259 := Cert.save (Cert.next d s258 op259) hint259
theorem check259 : Cert.Covers d s258 [op259] s259 :=
  Cert.certify d s258 op259 hint259 (Eq.refl true)

def hint260 : Cert.Hint := ⟨41, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s260 := Cert.save (Cert.next d s259 op260) hint260
theorem check260 : Cert.Covers d s259 [op260] s260 :=
  Cert.certify d s259 op260 hint260 (Eq.refl true)

def hint261 : Cert.Hint := ⟨41, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s261 := Cert.save (Cert.next d s260 op261) hint261
theorem check261 : Cert.Covers d s260 [op261] s261 :=
  Cert.certify d s260 op261 hint261 (Eq.refl true)

def hint262 : Cert.Hint := ⟨7, [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s262 := Cert.save (Cert.next d s261 op262) hint262
theorem check262 : Cert.Covers d s261 [op262] s262 :=
  Cert.certify d s261 op262 hint262 (Eq.refl true)

def hint263 : Cert.Hint := ⟨41, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s263 := Cert.save (Cert.next d s262 op263) hint263
theorem check263 : Cert.Covers d s262 [op263] s263 :=
  Cert.certify d s262 op263 hint263 (Eq.refl true)

def hint264 : Cert.Hint := ⟨41, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s264 := Cert.save (Cert.next d s263 op264) hint264
theorem check264 : Cert.Covers d s263 [op264] s264 :=
  Cert.certify d s263 op264 hint264 (Eq.refl true)

def hint265 : Cert.Hint := ⟨42, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s265 := Cert.save (Cert.next d s264 op265) hint265
theorem check265 : Cert.Covers d s264 [op265] s265 :=
  Cert.certify d s264 op265 hint265 (Eq.refl true)

def hint266 : Cert.Hint := ⟨42, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s266 := Cert.save (Cert.next d s265 op266) hint266
theorem check266 : Cert.Covers d s265 [op266] s266 :=
  Cert.certify d s265 op266 hint266 (Eq.refl true)

def hint267 : Cert.Hint := ⟨2, [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s267 := Cert.save (Cert.next d s266 op267) hint267
theorem check267 : Cert.Covers d s266 [op267] s267 :=
  Cert.certify d s266 op267 hint267 (Eq.refl true)

def hint268 : Cert.Hint := ⟨0, [], false⟩
def s268 := Cert.save (Cert.next d s267 op268) hint268
theorem check268 : Cert.Covers d s267 [op268] s268 :=
  Cert.certify d s267 op268 hint268 (Eq.refl true)

def hint269 : Cert.Hint := ⟨2, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s269 := Cert.save (Cert.next d s268 op269) hint269
theorem check269 : Cert.Covers d s268 [op269] s269 :=
  Cert.certify d s268 op269 hint269 (Eq.refl true)

def hint270 : Cert.Hint := ⟨7, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s270 := Cert.save (Cert.next d s269 op270) hint270
theorem check270 : Cert.Covers d s269 [op270] s270 :=
  Cert.certify d s269 op270 hint270 (Eq.refl true)

def hint271 : Cert.Hint := ⟨8, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s271 := Cert.save (Cert.next d s270 op271) hint271
theorem check271 : Cert.Covers d s270 [op271] s271 :=
  Cert.certify d s270 op271 hint271 (Eq.refl true)

def hint272 : Cert.Hint := ⟨9, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s272 := Cert.save (Cert.next d s271 op272) hint272
theorem check272 : Cert.Covers d s271 [op272] s272 :=
  Cert.certify d s271 op272 hint272 (Eq.refl true)

def hint273 : Cert.Hint := ⟨2, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s273 := Cert.save (Cert.next d s272 op273) hint273
theorem check273 : Cert.Covers d s272 [op273] s273 :=
  Cert.certify d s272 op273 hint273 (Eq.refl true)

def hint274 : Cert.Hint := ⟨9, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s274 := Cert.save (Cert.next d s273 op274) hint274
theorem check274 : Cert.Covers d s273 [op274] s274 :=
  Cert.certify d s273 op274 hint274 (Eq.refl true)

def hint275 : Cert.Hint := ⟨7, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s275 := Cert.save (Cert.next d s274 op275) hint275
theorem check275 : Cert.Covers d s274 [op275] s275 :=
  Cert.certify d s274 op275 hint275 (Eq.refl true)

def hint276 : Cert.Hint := ⟨7, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s276 := Cert.save (Cert.next d s275 op276) hint276
theorem check276 : Cert.Covers d s275 [op276] s276 :=
  Cert.certify d s275 op276 hint276 (Eq.refl true)

def hint277 : Cert.Hint := ⟨2, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s277 := Cert.save (Cert.next d s276 op277) hint277
theorem check277 : Cert.Covers d s276 [op277] s277 :=
  Cert.certify d s276 op277 hint277 (Eq.refl true)

def hint278 : Cert.Hint := ⟨2, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s278 := Cert.save (Cert.next d s277 op278) hint278
theorem check278 : Cert.Covers d s277 [op278] s278 :=
  Cert.certify d s277 op278 hint278 (Eq.refl true)

def hint279 : Cert.Hint := ⟨4, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s279 := Cert.save (Cert.next d s278 op279) hint279
theorem check279 : Cert.Covers d s278 [op279] s279 :=
  Cert.certify d s278 op279 hint279 (Eq.refl true)

def hint280 : Cert.Hint := ⟨2, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s280 := Cert.save (Cert.next d s279 op280) hint280
theorem check280 : Cert.Covers d s279 [op280] s280 :=
  Cert.certify d s279 op280 hint280 (Eq.refl true)

def hint281 : Cert.Hint := ⟨0, [], false⟩
def s281 := Cert.save (Cert.next d s280 op281) hint281
theorem check281 : Cert.Covers d s280 [op281] s281 :=
  Cert.certify d s280 op281 hint281 (Eq.refl true)

def hint282 : Cert.Hint := ⟨2, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s282 := Cert.save (Cert.next d s281 op282) hint282
theorem check282 : Cert.Covers d s281 [op282] s282 :=
  Cert.certify d s281 op282 hint282 (Eq.refl true)

def hint283 : Cert.Hint := ⟨4, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s283 := Cert.save (Cert.next d s282 op283) hint283
theorem check283 : Cert.Covers d s282 [op283] s283 :=
  Cert.certify d s282 op283 hint283 (Eq.refl true)

def hint284 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s284 := Cert.save (Cert.next d s283 op284) hint284
theorem check284 : Cert.Covers d s283 [op284] s284 :=
  Cert.certify d s283 op284 hint284 (Eq.refl true)

def hint285 : Cert.Hint := ⟨0, [], false⟩
def s285 := Cert.save (Cert.next d s284 op285) hint285
theorem check285 : Cert.Covers d s284 [op285] s285 :=
  Cert.certify d s284 op285 hint285 (Eq.refl true)

def hint286 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s286 := Cert.save (Cert.next d s285 op286) hint286
theorem check286 : Cert.Covers d s285 [op286] s286 :=
  Cert.certify d s285 op286 hint286 (Eq.refl true)

def hint287 : Cert.Hint := ⟨0, [], false⟩
def s287 := Cert.save (Cert.next d s286 op287) hint287
theorem check287 : Cert.Covers d s286 [op287] s287 :=
  Cert.certify d s286 op287 hint287 (Eq.refl true)

def hint288 : Cert.Hint := ⟨2, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s288 := Cert.save (Cert.next d s287 op288) hint288
theorem check288 : Cert.Covers d s287 [op288] s288 :=
  Cert.certify d s287 op288 hint288 (Eq.refl true)

def hint289 : Cert.Hint := ⟨0, [], false⟩
def s289 := Cert.save (Cert.next d s288 op289) hint289
theorem check289 : Cert.Covers d s288 [op289] s289 :=
  Cert.certify d s288 op289 hint289 (Eq.refl true)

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

theorem block169 : Cert.Covers d s168 [op169, op170, op171, op172, op173, op174, op175, op176, op177, op178, op179, op180, op181, op182, op183, op184, op185, op186, op187, op188, op189, op190, op191, op192] s192 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check169 check170) (Cert.join check171 check172)) (Cert.join (Cert.join check173 check174) (Cert.join check175 check176))) (Cert.join (Cert.join (Cert.join check177 check178) (Cert.join check179 check180)) (Cert.join (Cert.join check181 check182) (Cert.join check183 check184)))) (Cert.join (Cert.join (Cert.join check185 check186) (Cert.join check187 check188)) (Cert.join (Cert.join check189 check190) (Cert.join check191 check192))))

theorem block193 : Cert.Covers d s192 [op193, op194, op195, op196, op197, op198, op199, op200, op201, op202, op203, op204, op205, op206, op207, op208, op209, op210, op211, op212, op213, op214, op215, op216] s216 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check193 check194) (Cert.join check195 check196)) (Cert.join (Cert.join check197 check198) (Cert.join check199 check200))) (Cert.join (Cert.join (Cert.join check201 check202) (Cert.join check203 check204)) (Cert.join (Cert.join check205 check206) (Cert.join check207 check208)))) (Cert.join (Cert.join (Cert.join check209 check210) (Cert.join check211 check212)) (Cert.join (Cert.join check213 check214) (Cert.join check215 check216))))

theorem block217 : Cert.Covers d s216 [op217, op218, op219, op220, op221, op222, op223, op224, op225, op226, op227, op228, op229, op230, op231, op232, op233, op234, op235, op236, op237, op238, op239, op240] s240 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check217 check218) (Cert.join check219 check220)) (Cert.join (Cert.join check221 check222) (Cert.join check223 check224))) (Cert.join (Cert.join (Cert.join check225 check226) (Cert.join check227 check228)) (Cert.join (Cert.join check229 check230) (Cert.join check231 check232)))) (Cert.join (Cert.join (Cert.join check233 check234) (Cert.join check235 check236)) (Cert.join (Cert.join check237 check238) (Cert.join check239 check240))))

theorem block241 : Cert.Covers d s240 [op241, op242, op243, op244, op245, op246, op247, op248, op249, op250, op251, op252, op253, op254, op255, op256, op257, op258, op259, op260, op261, op262, op263, op264] s264 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check241 check242) (Cert.join check243 check244)) (Cert.join (Cert.join check245 check246) (Cert.join check247 check248))) (Cert.join (Cert.join (Cert.join check249 check250) (Cert.join check251 check252)) (Cert.join (Cert.join check253 check254) (Cert.join check255 check256)))) (Cert.join (Cert.join (Cert.join check257 check258) (Cert.join check259 check260)) (Cert.join (Cert.join check261 check262) (Cert.join check263 check264))))

theorem block265 : Cert.Covers d s264 [op265, op266, op267, op268, op269, op270, op271, op272, op273, op274, op275, op276, op277, op278, op279, op280, op281, op282, op283, op284, op285, op286, op287, op288] s288 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check265 check266) (Cert.join check267 check268)) (Cert.join (Cert.join check269 check270) (Cert.join check271 check272))) (Cert.join (Cert.join (Cert.join check273 check274) (Cert.join check275 check276)) (Cert.join (Cert.join check277 check278) (Cert.join check279 check280)))) (Cert.join (Cert.join (Cert.join check281 check282) (Cert.join check283 check284)) (Cert.join (Cert.join check285 check286) (Cert.join check287 check288))))

theorem block289 : Cert.Covers d s288 [op289] s289 :=
  check289

theorem certified : Cert.Covers d Cert.start d.code s289 :=
  (Cert.join (Cert.join (Cert.join (Cert.join block1 block25) (Cert.join block49 block73)) (Cert.join (Cert.join block97 block121) (Cert.join block145 block169))) (Cert.join (Cert.join (Cert.join block193 block217) (Cert.join block241 block265)) block289))

#print axioms certified
end StarkGen.FiatShamir.Discharge.Fixtures.RangeCheck
