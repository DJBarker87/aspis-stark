import StarkGen.Bytecode.WalkV2_packed11
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op202 : Instr := promote (.pack4 389 356 357 0 0)
def hint202 : Cert.Hint := ⟨389, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s202 := Cert.save (Cert.next paymentV2 s201 op202) hint202
theorem check202 : Cert.Covers paymentV2 s201 [op202] s202 :=
  Cert.certify paymentV2 s201 op202 hint202 (Eq.refl true)

def op203 : Instr := promote (.mul 390 358 381)
def hint203 : Cert.Hint := ⟨390, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s203 := Cert.save (Cert.next paymentV2 s202 op203) hint203
theorem check203 : Cert.Covers paymentV2 s202 [op203] s203 :=
  Cert.certify paymentV2 s202 op203 hint203 (Eq.refl true)

def op204 : Instr := promote (.sub 391 390 387)
def hint204 : Cert.Hint := ⟨391, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s204 := Cert.save (Cert.next paymentV2 s203 op204) hint204
theorem check204 : Cert.Covers paymentV2 s203 [op204] s204 :=
  Cert.certify paymentV2 s203 op204 hint204 (Eq.refl true)

def op205 : Instr := promote (.fma 392 154 391 0)
def hint205 : Cert.Hint := ⟨392, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s205 := Cert.save (Cert.next paymentV2 s204 op205) hint205
theorem check205 : Cert.Covers paymentV2 s204 [op205] s205 :=
  Cert.certify paymentV2 s204 op205 hint205 (Eq.refl true)

def op206 : Instr := promote (.mul 393 358 382)
def hint206 : Cert.Hint := ⟨393, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s206 := Cert.save (Cert.next paymentV2 s205 op206) hint206
theorem check206 : Cert.Covers paymentV2 s205 [op206] s206 :=
  Cert.certify paymentV2 s205 op206 hint206 (Eq.refl true)

def op207 : Instr := promote (.sub 394 393 388)
def hint207 : Cert.Hint := ⟨394, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s207 := Cert.save (Cert.next paymentV2 s206 op207) hint207
theorem check207 : Cert.Covers paymentV2 s206 [op207] s207 :=
  Cert.certify paymentV2 s206 op207 hint207 (Eq.refl true)

def op208 : Instr := promote (.fma 395 154 394 0)
def hint208 : Cert.Hint := ⟨395, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s208 := Cert.save (Cert.next paymentV2 s207 op208) hint208
theorem check208 : Cert.Covers paymentV2 s207 [op208] s208 :=
  Cert.certify paymentV2 s207 op208 hint208 (Eq.refl true)

def op209 : Instr := promote (.mul 396 358 383)
def hint209 : Cert.Hint := ⟨396, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s209 := Cert.save (Cert.next paymentV2 s208 op209) hint209
theorem check209 : Cert.Covers paymentV2 s208 [op209] s209 :=
  Cert.certify paymentV2 s208 op209 hint209 (Eq.refl true)

def op210 : Instr := promote (.sub 397 396 389)
def hint210 : Cert.Hint := ⟨397, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s210 := Cert.save (Cert.next paymentV2 s209 op210) hint210
theorem check210 : Cert.Covers paymentV2 s209 [op210] s210 :=
  Cert.certify paymentV2 s209 op210 hint210 (Eq.refl true)

def op211 : Instr := promote (.fma 398 154 397 0)
def hint211 : Cert.Hint := ⟨398, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s211 := Cert.save (Cert.next paymentV2 s210 op211) hint211
theorem check211 : Cert.Covers paymentV2 s210 [op211] s211 :=
  Cert.certify paymentV2 s210 op211 hint211 (Eq.refl true)

def op212 : Instr := promote (.pack4 399 359 360 361 362)
def hint212 : Cert.Hint := ⟨399, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s212 := Cert.save (Cert.next paymentV2 s211 op212) hint212
theorem check212 : Cert.Covers paymentV2 s211 [op212] s212 :=
  Cert.certify paymentV2 s211 op212 hint212 (Eq.refl true)

def op213 : Instr := promote (.pack4 400 363 364 365 366)
def hint213 : Cert.Hint := ⟨400, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s213 := Cert.save (Cert.next paymentV2 s212 op213) hint213
theorem check213 : Cert.Covers paymentV2 s212 [op213] s213 :=
  Cert.certify paymentV2 s212 op213 hint213 (Eq.refl true)

def op214 : Instr := promote (.pack4 401 367 368 0 0)
def hint214 : Cert.Hint := ⟨401, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s214 := Cert.save (Cert.next paymentV2 s213 op214) hint214
theorem check214 : Cert.Covers paymentV2 s213 [op214] s214 :=
  Cert.certify paymentV2 s213 op214 hint214 (Eq.refl true)

def op215 : Instr := promote (.mul 402 369 384)
def hint215 : Cert.Hint := ⟨402, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s215 := Cert.save (Cert.next paymentV2 s214 op215) hint215
theorem check215 : Cert.Covers paymentV2 s214 [op215] s215 :=
  Cert.certify paymentV2 s214 op215 hint215 (Eq.refl true)

def op216 : Instr := promote (.sub 403 402 399)
def hint216 : Cert.Hint := ⟨403, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s216 := Cert.save (Cert.next paymentV2 s215 op216) hint216
theorem check216 : Cert.Covers paymentV2 s215 [op216] s216 :=
  Cert.certify paymentV2 s215 op216 hint216 (Eq.refl true)

def op217 : Instr := promote (.fma 404 143 403 392)
def hint217 : Cert.Hint := ⟨404, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s217 := Cert.save (Cert.next paymentV2 s216 op217) hint217
theorem check217 : Cert.Covers paymentV2 s216 [op217] s217 :=
  Cert.certify paymentV2 s216 op217 hint217 (Eq.refl true)

theorem block14 : Cert.Covers paymentV2 s201 (upgrade packed12) s217 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check202 check203) (Cert.join check204 check205)) (Cert.join (Cert.join check206 check207) (Cert.join check208 check209))) (Cert.join (Cert.join (Cert.join check210 check211) (Cert.join check212 check213)) (Cert.join (Cert.join check214 check215) (Cert.join check216 check217))))
end StarkGen.Bytecode.Payment.W2
