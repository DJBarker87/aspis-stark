import StarkGen.Bytecode.WalkV1_packed11
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op203 : Instr := .pack4 389 356 357 0 0
def hint203 : Cert.Hint := ⟨389, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s203 := Cert.save (Cert.next payment_description s202 op203) hint203
theorem check203 : Cert.Covers payment_description s202 [op203] s203 :=
  Cert.certify payment_description s202 op203 hint203 (Eq.refl true)

def op204 : Instr := .mul 390 358 381
def hint204 : Cert.Hint := ⟨390, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s204 := Cert.save (Cert.next payment_description s203 op204) hint204
theorem check204 : Cert.Covers payment_description s203 [op204] s204 :=
  Cert.certify payment_description s203 op204 hint204 (Eq.refl true)

def op205 : Instr := .sub 391 390 387
def hint205 : Cert.Hint := ⟨391, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s205 := Cert.save (Cert.next payment_description s204 op205) hint205
theorem check205 : Cert.Covers payment_description s204 [op205] s205 :=
  Cert.certify payment_description s204 op205 hint205 (Eq.refl true)

def op206 : Instr := .fma 392 154 391 0
def hint206 : Cert.Hint := ⟨392, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s206 := Cert.save (Cert.next payment_description s205 op206) hint206
theorem check206 : Cert.Covers payment_description s205 [op206] s206 :=
  Cert.certify payment_description s205 op206 hint206 (Eq.refl true)

def op207 : Instr := .mul 393 358 382
def hint207 : Cert.Hint := ⟨393, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s207 := Cert.save (Cert.next payment_description s206 op207) hint207
theorem check207 : Cert.Covers payment_description s206 [op207] s207 :=
  Cert.certify payment_description s206 op207 hint207 (Eq.refl true)

def op208 : Instr := .sub 394 393 388
def hint208 : Cert.Hint := ⟨394, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s208 := Cert.save (Cert.next payment_description s207 op208) hint208
theorem check208 : Cert.Covers payment_description s207 [op208] s208 :=
  Cert.certify payment_description s207 op208 hint208 (Eq.refl true)

def op209 : Instr := .fma 395 154 394 0
def hint209 : Cert.Hint := ⟨395, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s209 := Cert.save (Cert.next payment_description s208 op209) hint209
theorem check209 : Cert.Covers payment_description s208 [op209] s209 :=
  Cert.certify payment_description s208 op209 hint209 (Eq.refl true)

def op210 : Instr := .mul 396 358 383
def hint210 : Cert.Hint := ⟨396, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s210 := Cert.save (Cert.next payment_description s209 op210) hint210
theorem check210 : Cert.Covers payment_description s209 [op210] s210 :=
  Cert.certify payment_description s209 op210 hint210 (Eq.refl true)

def op211 : Instr := .sub 397 396 389
def hint211 : Cert.Hint := ⟨397, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s211 := Cert.save (Cert.next payment_description s210 op211) hint211
theorem check211 : Cert.Covers payment_description s210 [op211] s211 :=
  Cert.certify payment_description s210 op211 hint211 (Eq.refl true)

def op212 : Instr := .fma 398 154 397 0
def hint212 : Cert.Hint := ⟨398, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s212 := Cert.save (Cert.next payment_description s211 op212) hint212
theorem check212 : Cert.Covers payment_description s211 [op212] s212 :=
  Cert.certify payment_description s211 op212 hint212 (Eq.refl true)

def op213 : Instr := .pack4 399 359 360 361 362
def hint213 : Cert.Hint := ⟨399, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s213 := Cert.save (Cert.next payment_description s212 op213) hint213
theorem check213 : Cert.Covers payment_description s212 [op213] s213 :=
  Cert.certify payment_description s212 op213 hint213 (Eq.refl true)

def op214 : Instr := .pack4 400 363 364 365 366
def hint214 : Cert.Hint := ⟨400, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s214 := Cert.save (Cert.next payment_description s213 op214) hint214
theorem check214 : Cert.Covers payment_description s213 [op214] s214 :=
  Cert.certify payment_description s213 op214 hint214 (Eq.refl true)

def op215 : Instr := .pack4 401 367 368 0 0
def hint215 : Cert.Hint := ⟨401, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s215 := Cert.save (Cert.next payment_description s214 op215) hint215
theorem check215 : Cert.Covers payment_description s214 [op215] s215 :=
  Cert.certify payment_description s214 op215 hint215 (Eq.refl true)

def op216 : Instr := .mul 402 369 384
def hint216 : Cert.Hint := ⟨402, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s216 := Cert.save (Cert.next payment_description s215 op216) hint216
theorem check216 : Cert.Covers payment_description s215 [op216] s216 :=
  Cert.certify payment_description s215 op216 hint216 (Eq.refl true)

def op217 : Instr := .sub 403 402 399
def hint217 : Cert.Hint := ⟨403, [[2, 2, 2, 2, 2, 2, 1, 1, 1, 1]], true⟩
def s217 := Cert.save (Cert.next payment_description s216 op217) hint217
theorem check217 : Cert.Covers payment_description s216 [op217] s217 :=
  Cert.certify payment_description s216 op217 hint217 (Eq.refl true)

def op218 : Instr := .fma 404 143 403 392
def hint218 : Cert.Hint := ⟨404, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s218 := Cert.save (Cert.next payment_description s217 op218) hint218
theorem check218 : Cert.Covers payment_description s217 [op218] s218 :=
  Cert.certify payment_description s217 op218 hint218 (Eq.refl true)

theorem block14 : Cert.Covers payment_description s202 packed12 s218 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check203 check204) (Cert.join check205 check206)) (Cert.join (Cert.join check207 check208) (Cert.join check209 check210))) (Cert.join (Cert.join (Cert.join check211 check212) (Cert.join check213 check214)) (Cert.join (Cert.join check215 check216) (Cert.join check217 check218))))
end StarkGen.Bytecode.Payment.W1
