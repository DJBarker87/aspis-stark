import StarkGen.Bytecode.WalkV2_packed9
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op170 : Instr := promote (.pma 327 300 307 309 310 311 312)
def hint170 : Cert.Hint := ⟨327, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s170 := Cert.save (Cert.next paymentV2 s169 op170) hint170
theorem check170 : Cert.Covers paymentV2 s169 [op170] s170 :=
  Cert.certify paymentV2 s169 op170 hint170 (Eq.refl true)

def op171 : Instr := promote (.pma 328 301 307 313 314 315 316)
def hint171 : Cert.Hint := ⟨328, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s171 := Cert.save (Cert.next paymentV2 s170 op171) hint171
theorem check171 : Cert.Covers paymentV2 s170 [op171] s171 :=
  Cert.certify paymentV2 s170 op171 hint171 (Eq.refl true)

def op172 : Instr := promote (.pma 329 302 307 273 276 279 282)
def hint172 : Cert.Hint := ⟨329, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s172 := Cert.save (Cert.next paymentV2 s171 op172) hint172
theorem check172 : Cert.Covers paymentV2 s171 [op172] s172 :=
  Cert.certify paymentV2 s171 op172 hint172 (Eq.refl true)

def op173 : Instr := promote (.pma 330 303 307 285 288 291 294)
def hint173 : Cert.Hint := ⟨330, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s173 := Cert.save (Cert.next paymentV2 s172 op173) hint173
theorem check173 : Cert.Covers paymentV2 s172 [op173] s173 :=
  Cert.certify paymentV2 s172 op173 hint173 (Eq.refl true)

def op174 : Instr := promote (.pma 331 304 307 317 318 319 320)
def hint174 : Cert.Hint := ⟨331, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s174 := Cert.save (Cert.next paymentV2 s173 op174) hint174
theorem check174 : Cert.Covers paymentV2 s173 [op174] s174 :=
  Cert.certify paymentV2 s173 op174 hint174 (Eq.refl true)

def op175 : Instr := promote (.pma 332 305 307 321 322 324 0)
def hint175 : Cert.Hint := ⟨332, [[3, 5, 7, 9, 11, 13, 15, 17, 19, 21]], true⟩
def s175 := Cert.save (Cert.next paymentV2 s174 op175) hint175
theorem check175 : Cert.Covers paymentV2 s174 [op175] s175 :=
  Cert.certify paymentV2 s174 op175 hint175 (Eq.refl true)

def op176 : Instr := promote (.sub 333 2 3)
def hint176 : Cert.Hint := ⟨333, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s176 := Cert.save (Cert.next paymentV2 s175 op176) hint176
theorem check176 : Cert.Covers paymentV2 s175 [op176] s176 :=
  Cert.certify paymentV2 s175 op176 hint176 (Eq.refl true)

def op177 : Instr := promote (.sub 334 333 4)
def hint177 : Cert.Hint := ⟨334, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s177 := Cert.save (Cert.next paymentV2 s176 op177) hint177
theorem check177 : Cert.Covers paymentV2 s176 [op177] s177 :=
  Cert.certify paymentV2 s176 op177 hint177 (Eq.refl true)

def op178 : Instr := promote (.mul 335 307 334)
def hint178 : Cert.Hint := ⟨335, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s178 := Cert.save (Cert.next paymentV2 s177 op178) hint178
theorem check178 : Cert.Covers paymentV2 s177 [op178] s178 :=
  Cert.certify paymentV2 s177 op178 hint178 (Eq.refl true)

def op179 : Instr := promote (.ldpub 336 41)
def hint179 : Cert.Hint := ⟨336, [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]], true⟩
def s179 := Cert.save (Cert.next paymentV2 s178 op179) hint179
theorem check179 : Cert.Covers paymentV2 s178 [op179] s179 :=
  Cert.certify paymentV2 s178 op179 hint179 (Eq.refl true)

def op180 : Instr := promote (.sub 337 29 30)
def hint180 : Cert.Hint := ⟨337, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s180 := Cert.save (Cert.next paymentV2 s179 op180) hint180
theorem check180 : Cert.Covers paymentV2 s179 [op180] s180 :=
  Cert.certify paymentV2 s179 op180 hint180 (Eq.refl true)

def op181 : Instr := promote (.sub 338 337 336)
def hint181 : Cert.Hint := ⟨338, [[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]], true⟩
def s181 := Cert.save (Cert.next paymentV2 s180 op181) hint181
theorem check181 : Cert.Covers paymentV2 s180 [op181] s181 :=
  Cert.certify paymentV2 s180 op181 hint181 (Eq.refl true)

def op182 : Instr := promote (.mul 339 307 338)
def hint182 : Cert.Hint := ⟨339, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s182 := Cert.save (Cert.next paymentV2 s181 op182) hint182
theorem check182 : Cert.Covers paymentV2 s181 [op182] s182 :=
  Cert.certify paymentV2 s181 op182 hint182 (Eq.refl true)

def op183 : Instr := promote (.pack4 340 0 335 339 0)
def hint183 : Cert.Hint := ⟨340, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s183 := Cert.save (Cert.next paymentV2 s182 op183) hint183
theorem check183 : Cert.Covers paymentV2 s182 [op183] s183 :=
  Cert.certify paymentV2 s182 op183 hint183 (Eq.refl true)

def op184 : Instr := promote (.add 341 306 340)
def hint184 : Cert.Hint := ⟨341, [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], true⟩
def s184 := Cert.save (Cert.next paymentV2 s183 op184) hint184
theorem check184 : Cert.Covers paymentV2 s183 [op184] s184 :=
  Cert.certify paymentV2 s183 op184 hint184 (Eq.refl true)

def op185 : Instr := promote (.mul 342 142 152)
def hint185 : Cert.Hint := ⟨342, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s185 := Cert.save (Cert.next paymentV2 s184 op185) hint185
theorem check185 : Cert.Covers paymentV2 s184 [op185] s185 :=
  Cert.certify paymentV2 s184 op185 hint185 (Eq.refl true)

theorem block12 : Cert.Covers paymentV2 s169 (upgrade packed10) s185 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check170 check171) (Cert.join check172 check173)) (Cert.join (Cert.join check174 check175) (Cert.join check176 check177))) (Cert.join (Cert.join (Cert.join check178 check179) (Cert.join check180 check181)) (Cert.join (Cert.join check182 check183) (Cert.join check184 check185))))
end StarkGen.Bytecode.Payment.W2
