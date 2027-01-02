import StarkGen.Bytecode.WalkV1_lookup
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op256 : Instr := .emit 160
def hint256 : Cert.Hint := ⟨0, [], true⟩
def s256 := Cert.save (Cert.next payment_description s255 op256) hint256
theorem check256 : Cert.Covers payment_description s255 [op256] s256 :=
  Cert.certify payment_description s255 op256 hint256 (Eq.refl true)

def op257 : Instr := .emit 161
def hint257 : Cert.Hint := ⟨0, [], true⟩
def s257 := Cert.save (Cert.next payment_description s256 op257) hint257
theorem check257 : Cert.Covers payment_description s256 [op257] s257 :=
  Cert.certify payment_description s256 op257 hint257 (Eq.refl true)

def op258 : Instr := .emit 162
def hint258 : Cert.Hint := ⟨0, [], true⟩
def s258 := Cert.save (Cert.next payment_description s257 op258) hint258
theorem check258 : Cert.Covers payment_description s257 [op258] s258 :=
  Cert.certify payment_description s257 op258 hint258 (Eq.refl true)

def op259 : Instr := .emit 163
def hint259 : Cert.Hint := ⟨0, [], true⟩
def s259 := Cert.save (Cert.next payment_description s258 op259) hint259
theorem check259 : Cert.Covers payment_description s258 [op259] s259 :=
  Cert.certify payment_description s258 op259 hint259 (Eq.refl true)

def op260 : Instr := .emit 164
def hint260 : Cert.Hint := ⟨0, [], true⟩
def s260 := Cert.save (Cert.next payment_description s259 op260) hint260
theorem check260 : Cert.Covers payment_description s259 [op260] s260 :=
  Cert.certify payment_description s259 op260 hint260 (Eq.refl true)

def op261 : Instr := .emit 165
def hint261 : Cert.Hint := ⟨0, [], true⟩
def s261 := Cert.save (Cert.next payment_description s260 op261) hint261
theorem check261 : Cert.Covers payment_description s260 [op261] s261 :=
  Cert.certify payment_description s260 op261 hint261 (Eq.refl true)

def op262 : Instr := .emit 166
def hint262 : Cert.Hint := ⟨0, [], true⟩
def s262 := Cert.save (Cert.next payment_description s261 op262) hint262
theorem check262 : Cert.Covers payment_description s261 [op262] s262 :=
  Cert.certify payment_description s261 op262 hint262 (Eq.refl true)

def op263 : Instr := .emit 346
def hint263 : Cert.Hint := ⟨0, [], true⟩
def s263 := Cert.save (Cert.next payment_description s262 op263) hint263
theorem check263 : Cert.Covers payment_description s262 [op263] s263 :=
  Cert.certify payment_description s262 op263 hint263 (Eq.refl true)

def op264 : Instr := .emit 193
def hint264 : Cert.Hint := ⟨0, [], true⟩
def s264 := Cert.save (Cert.next payment_description s263 op264) hint264
theorem check264 : Cert.Covers payment_description s263 [op264] s264 :=
  Cert.certify payment_description s263 op264 hint264 (Eq.refl true)

def op265 : Instr := .emit 195
def hint265 : Cert.Hint := ⟨0, [], true⟩
def s265 := Cert.save (Cert.next payment_description s264 op265) hint265
theorem check265 : Cert.Covers payment_description s264 [op265] s265 :=
  Cert.certify payment_description s264 op265 hint265 (Eq.refl true)

def op266 : Instr := .emit 198
def hint266 : Cert.Hint := ⟨0, [], true⟩
def s266 := Cert.save (Cert.next payment_description s265 op266) hint266
theorem check266 : Cert.Covers payment_description s265 [op266] s266 :=
  Cert.certify payment_description s265 op266 hint266 (Eq.refl true)

def op267 : Instr := .emit 199
def hint267 : Cert.Hint := ⟨0, [], true⟩
def s267 := Cert.save (Cert.next payment_description s266 op267) hint267
theorem check267 : Cert.Covers payment_description s266 [op267] s267 :=
  Cert.certify payment_description s266 op267 hint267 (Eq.refl true)

def op268 : Instr := .emit 202
def hint268 : Cert.Hint := ⟨0, [], true⟩
def s268 := Cert.save (Cert.next payment_description s267 op268) hint268
theorem check268 : Cert.Covers payment_description s267 [op268] s268 :=
  Cert.certify payment_description s267 op268 hint268 (Eq.refl true)

def op269 : Instr := .emit 256
def hint269 : Cert.Hint := ⟨0, [], true⟩
def s269 := Cert.save (Cert.next payment_description s268 op269) hint269
theorem check269 : Cert.Covers payment_description s268 [op269] s269 :=
  Cert.certify payment_description s268 op269 hint269 (Eq.refl true)

def op270 : Instr := .emit 257
def hint270 : Cert.Hint := ⟨0, [], true⟩
def s270 := Cert.save (Cert.next payment_description s269 op270) hint270
theorem check270 : Cert.Covers payment_description s269 [op270] s270 :=
  Cert.certify payment_description s269 op270 hint270 (Eq.refl true)

def op271 : Instr := .emit 259
def hint271 : Cert.Hint := ⟨0, [], true⟩
def s271 := Cert.save (Cert.next payment_description s270 op271) hint271
theorem check271 : Cert.Covers payment_description s270 [op271] s271 :=
  Cert.certify payment_description s270 op271 hint271 (Eq.refl true)

def op272 : Instr := .emit 260
def hint272 : Cert.Hint := ⟨0, [], true⟩
def s272 := Cert.save (Cert.next payment_description s271 op272) hint272
theorem check272 : Cert.Covers payment_description s271 [op272] s272 :=
  Cert.certify payment_description s271 op272 hint272 (Eq.refl true)

def op273 : Instr := .emit 261
def hint273 : Cert.Hint := ⟨0, [], true⟩
def s273 := Cert.save (Cert.next payment_description s272 op273) hint273
theorem check273 : Cert.Covers payment_description s272 [op273] s273 :=
  Cert.certify payment_description s272 op273 hint273 (Eq.refl true)

def op274 : Instr := .emit 263
def hint274 : Cert.Hint := ⟨0, [], true⟩
def s274 := Cert.save (Cert.next payment_description s273 op274) hint274
theorem check274 : Cert.Covers payment_description s273 [op274] s274 :=
  Cert.certify payment_description s273 op274 hint274 (Eq.refl true)

def op275 : Instr := .emit 325
def hint275 : Cert.Hint := ⟨0, [], true⟩
def s275 := Cert.save (Cert.next payment_description s274 op275) hint275
theorem check275 : Cert.Covers payment_description s274 [op275] s275 :=
  Cert.certify payment_description s274 op275 hint275 (Eq.refl true)

def op276 : Instr := .emit 326
def hint276 : Cert.Hint := ⟨0, [], true⟩
def s276 := Cert.save (Cert.next payment_description s275 op276) hint276
theorem check276 : Cert.Covers payment_description s275 [op276] s276 :=
  Cert.certify payment_description s275 op276 hint276 (Eq.refl true)

def op277 : Instr := .emit 327
def hint277 : Cert.Hint := ⟨0, [], true⟩
def s277 := Cert.save (Cert.next payment_description s276 op277) hint277
theorem check277 : Cert.Covers payment_description s276 [op277] s277 :=
  Cert.certify payment_description s276 op277 hint277 (Eq.refl true)

def op278 : Instr := .emit 328
def hint278 : Cert.Hint := ⟨0, [], true⟩
def s278 := Cert.save (Cert.next payment_description s277 op278) hint278
theorem check278 : Cert.Covers payment_description s277 [op278] s278 :=
  Cert.certify payment_description s277 op278 hint278 (Eq.refl true)

def op279 : Instr := .emit 329
def hint279 : Cert.Hint := ⟨0, [], true⟩
def s279 := Cert.save (Cert.next payment_description s278 op279) hint279
theorem check279 : Cert.Covers payment_description s278 [op279] s279 :=
  Cert.certify payment_description s278 op279 hint279 (Eq.refl true)

def op280 : Instr := .emit 330
def hint280 : Cert.Hint := ⟨0, [], true⟩
def s280 := Cert.save (Cert.next payment_description s279 op280) hint280
theorem check280 : Cert.Covers payment_description s279 [op280] s280 :=
  Cert.certify payment_description s279 op280 hint280 (Eq.refl true)

def op281 : Instr := .emit 331
def hint281 : Cert.Hint := ⟨0, [], true⟩
def s281 := Cert.save (Cert.next payment_description s280 op281) hint281
theorem check281 : Cert.Covers payment_description s280 [op281] s281 :=
  Cert.certify payment_description s280 op281 hint281 (Eq.refl true)

def op282 : Instr := .emit 332
def hint282 : Cert.Hint := ⟨0, [], true⟩
def s282 := Cert.save (Cert.next payment_description s281 op282) hint282
theorem check282 : Cert.Covers payment_description s281 [op282] s282 :=
  Cert.certify payment_description s281 op282 hint282 (Eq.refl true)

def op283 : Instr := .emit 341
def hint283 : Cert.Hint := ⟨0, [], true⟩
def s283 := Cert.save (Cert.next payment_description s282 op283) hint283
theorem check283 : Cert.Covers payment_description s282 [op283] s283 :=
  Cert.certify payment_description s282 op283 hint283 (Eq.refl true)

def op284 : Instr := .emit 416
def hint284 : Cert.Hint := ⟨0, [], true⟩
def s284 := Cert.save (Cert.next payment_description s283 op284) hint284
theorem check284 : Cert.Covers payment_description s283 [op284] s284 :=
  Cert.certify payment_description s283 op284 hint284 (Eq.refl true)

def op285 : Instr := .emit 419
def hint285 : Cert.Hint := ⟨0, [], true⟩
def s285 := Cert.save (Cert.next payment_description s284 op285) hint285
theorem check285 : Cert.Covers payment_description s284 [op285] s285 :=
  Cert.certify payment_description s284 op285 hint285 (Eq.refl true)

def op286 : Instr := .emit 438
def hint286 : Cert.Hint := ⟨0, [], true⟩
def s286 := Cert.save (Cert.next payment_description s285 op286) hint286
theorem check286 : Cert.Covers payment_description s285 [op286] s286 :=
  Cert.certify payment_description s285 op286 hint286 (Eq.refl true)

def op287 : Instr := .emit 444
def hint287 : Cert.Hint := ⟨0, [], true⟩
def s287 := Cert.save (Cert.next payment_description s286 op287) hint287
theorem check287 : Cert.Covers payment_description s286 [op287] s287 :=
  Cert.certify payment_description s286 op287 hint287 (Eq.refl true)

def op288 : Instr := .emit 445
def hint288 : Cert.Hint := ⟨0, [], true⟩
def s288 := Cert.save (Cert.next payment_description s287 op288) hint288
theorem check288 : Cert.Covers payment_description s287 [op288] s288 :=
  Cert.certify payment_description s287 op288 hint288 (Eq.refl true)

theorem block19 : Cert.Covers payment_description s255 emit s288 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join check256 check257) (Cert.join check258 check259)) (Cert.join (Cert.join check260 check261) (Cert.join check262 check263))) (Cert.join (Cert.join (Cert.join check264 check265) (Cert.join check266 check267)) (Cert.join (Cert.join check268 check269) (Cert.join check270 check271)))) (Cert.join (Cert.join (Cert.join (Cert.join check272 check273) (Cert.join check274 check275)) (Cert.join (Cert.join check276 check277) (Cert.join check278 check279))) (Cert.join (Cert.join (Cert.join check280 check281) (Cert.join check282 check283)) (Cert.join (Cert.join check284 check285) (Cert.join check286 check287))))) check288)
end StarkGen.Bytecode.Payment.W1
