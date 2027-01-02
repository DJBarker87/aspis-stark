import StarkGen.Bytecode.WalkV1_packed10
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op187 : Instr := .sqsub 343 2
def hint187 : Cert.Hint := ⟨343, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s187 := Cert.save (Cert.next payment_description s186 op187) hint187
theorem check187 : Cert.Covers payment_description s186 [op187] s187 :=
  Cert.certify payment_description s186 op187 hint187 (Eq.refl true)

def op188 : Instr := .sub 344 1 2
def hint188 : Cert.Hint := ⟨344, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s188 := Cert.save (Cert.next payment_description s187 op188) hint188
theorem check188 : Cert.Covers payment_description s187 [op188] s188 :=
  Cert.certify payment_description s187 op188 hint188 (Eq.refl true)

def op189 : Instr := .mul 345 3 344
def hint189 : Cert.Hint := ⟨345, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s189 := Cert.save (Cert.next payment_description s188 op189) hint189
theorem check189 : Cert.Covers payment_description s188 [op189] s189 :=
  Cert.certify payment_description s188 op189 hint189 (Eq.refl true)

def op190 : Instr := .pma 346 192 342 343 345 0 0
def hint190 : Cert.Hint := ⟨346, [[3, 3, 3, 3, 3, 3, 3, 3, 3, 3]], true⟩
def s190 := Cert.save (Cert.next payment_description s189 op190) hint190
theorem check190 : Cert.Covers payment_description s189 [op190] s190 :=
  Cert.certify payment_description s189 op190 hint190 (Eq.refl true)

def op191 : Instr := .linc 347 [(112, .pub 21),
  (113, .pub 22),
  (114, .pub 23),
  (115, .pub 24),
  (116, .pub 25),
  (117, .pub 26),
  (118, .pub 27),
  (119, .pub 28),
  (120, .pub 29),
  (121, .pub 30),
  (122, .pub 31),
  (123, .pub 32),
  (124, .pub 33),
  (125, .pub 34),
  (126, .pub 35),
  (127, .pub 36),
  (128, .pub 37),
  (129, .pub 38),
  (130, .pub 39),
  (131, .pub 40)]
def hint191 : Cert.Hint := ⟨347, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s191 := Cert.save (Cert.next payment_description s190 op191) hint191
theorem check191 : Cert.Covers payment_description s190 [op191] s191 :=
  Cert.certify payment_description s190 op191 hint191 (Eq.refl true)

-- dots block
def op192 : Instr := .dots 348 10 true [⟨135, .pub 44, .always⟩,
  ⟨105, .pub 54, .always⟩,
  ⟨107, .pub 64, .ifOne 0⟩,
  ⟨110, .pub 74, .always⟩,
  ⟨132, .pub 84, .always⟩,
  ⟨347, .pub 94, .always⟩]
def hint192 : Cert.Hint := ⟨348, (List.replicate 11 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0]), true⟩
def s192 := Cert.save (Cert.next payment_description s191 op192) hint192
theorem check192 : Cert.Covers payment_description s191 [op192] s192 :=
  Cert.certify payment_description s191 op192 hint192 (Eq.refl true)

-- dots block
def op193 : Instr := .dots 359 10 true [⟨113, .pool 0, .ifZero 1⟩,
  ⟨114, .pool 10, .ifZero 2⟩,
  ⟨115, .pool 20, .ifZero 3⟩,
  ⟨116, .pool 30, .ifZero 4⟩,
  ⟨117, .pool 40, .ifZero 5⟩,
  ⟨118, .pool 50, .ifZero 6⟩,
  ⟨119, .pool 60, .ifZero 7⟩,
  ⟨120, .pool 70, .ifZero 8⟩,
  ⟨121, .pool 80, .ifZero 9⟩,
  ⟨122, .pool 90, .ifZero 10⟩,
  ⟨123, .pool 100, .ifZero 11⟩,
  ⟨124, .pool 110, .ifZero 12⟩,
  ⟨125, .pool 120, .ifZero 13⟩,
  ⟨126, .pool 130, .ifZero 14⟩,
  ⟨127, .pool 140, .ifZero 15⟩,
  ⟨128, .pool 150, .ifZero 16⟩,
  ⟨129, .pool 160, .ifZero 17⟩,
  ⟨130, .pool 170, .ifZero 18⟩,
  ⟨131, .pool 180, .ifZero 19⟩,
  ⟨132, .pool 190, .ifZero 20⟩]
def hint193 : Cert.Hint := ⟨359, (List.replicate 11 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0]), true⟩
def s193 := Cert.save (Cert.next payment_description s192 op193) hint193
theorem check193 : Cert.Covers payment_description s192 [op193] s193 :=
  Cert.certify payment_description s192 op193 hint193 (Eq.refl true)

-- dots block
def op194 : Instr := .dots 370 10 true [⟨113, .pub 104, .ifOne 1⟩,
  ⟨114, .pub 114, .ifOne 2⟩,
  ⟨115, .pub 124, .ifOne 3⟩,
  ⟨116, .pub 134, .ifOne 4⟩,
  ⟨117, .pub 144, .ifOne 5⟩,
  ⟨118, .pub 154, .ifOne 6⟩,
  ⟨119, .pub 164, .ifOne 7⟩,
  ⟨120, .pub 174, .ifOne 8⟩,
  ⟨121, .pub 184, .ifOne 9⟩,
  ⟨122, .pub 194, .ifOne 10⟩,
  ⟨123, .pub 204, .ifOne 11⟩,
  ⟨124, .pub 214, .ifOne 12⟩,
  ⟨125, .pub 224, .ifOne 13⟩,
  ⟨126, .pub 234, .ifOne 14⟩,
  ⟨127, .pub 244, .ifOne 15⟩,
  ⟨128, .pub 254, .ifOne 16⟩,
  ⟨129, .pub 264, .ifOne 17⟩,
  ⟨130, .pub 274, .ifOne 18⟩,
  ⟨131, .pub 284, .ifOne 19⟩,
  ⟨132, .pub 294, .ifOne 20⟩]
def hint194 : Cert.Hint := ⟨370, (List.replicate 11 [1, 1, 1, 1, 1, 1, 0, 0, 0, 0]), true⟩
def s194 := Cert.save (Cert.next payment_description s193 op194) hint194
theorem check194 : Cert.Covers payment_description s193 [op194] s194 :=
  Cert.certify payment_description s193 op194 hint194 (Eq.refl true)

def op195 : Instr := .pack4 381 2 3 4 5
def hint195 : Cert.Hint := ⟨381, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s195 := Cert.save (Cert.next payment_description s194 op195) hint195
theorem check195 : Cert.Covers payment_description s194 [op195] s195 :=
  Cert.certify payment_description s194 op195 hint195 (Eq.refl true)

def op196 : Instr := .pack4 382 6 7 8 9
def hint196 : Cert.Hint := ⟨382, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s196 := Cert.save (Cert.next payment_description s195 op196) hint196
theorem check196 : Cert.Covers payment_description s195 [op196] s196 :=
  Cert.certify payment_description s195 op196 hint196 (Eq.refl true)

def op197 : Instr := .pack4 383 10 11 0 0
def hint197 : Cert.Hint := ⟨383, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s197 := Cert.save (Cert.next payment_description s196 op197) hint197
theorem check197 : Cert.Covers payment_description s196 [op197] s197 :=
  Cert.certify payment_description s196 op197 hint197 (Eq.refl true)

def op198 : Instr := .pack4 384 12 13 14 15
def hint198 : Cert.Hint := ⟨384, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s198 := Cert.save (Cert.next payment_description s197 op198) hint198
theorem check198 : Cert.Covers payment_description s197 [op198] s198 :=
  Cert.certify payment_description s197 op198 hint198 (Eq.refl true)

def op199 : Instr := .pack4 385 16 17 18 19
def hint199 : Cert.Hint := ⟨385, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s199 := Cert.save (Cert.next payment_description s198 op199) hint199
theorem check199 : Cert.Covers payment_description s198 [op199] s199 :=
  Cert.certify payment_description s198 op199 hint199 (Eq.refl true)

def op200 : Instr := .pack4 386 20 21 0 0
def hint200 : Cert.Hint := ⟨386, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s200 := Cert.save (Cert.next payment_description s199 op200) hint200
theorem check200 : Cert.Covers payment_description s199 [op200] s200 :=
  Cert.certify payment_description s199 op200 hint200 (Eq.refl true)

def op201 : Instr := .pack4 387 348 349 350 351
def hint201 : Cert.Hint := ⟨387, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s201 := Cert.save (Cert.next payment_description s200 op201) hint201
theorem check201 : Cert.Covers payment_description s200 [op201] s201 :=
  Cert.certify payment_description s200 op201 hint201 (Eq.refl true)

def op202 : Instr := .pack4 388 352 353 354 355
def hint202 : Cert.Hint := ⟨388, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s202 := Cert.save (Cert.next payment_description s201 op202) hint202
theorem check202 : Cert.Covers payment_description s201 [op202] s202 :=
  Cert.certify payment_description s201 op202 hint202 (Eq.refl true)

theorem block13 : Cert.Covers payment_description s186 packed11 s202 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check187 check188) (Cert.join check189 check190)) (Cert.join (Cert.join check191 check192) (Cert.join check193 check194))) (Cert.join (Cert.join (Cert.join check195 check196) (Cert.join check197 check198)) (Cert.join (Cert.join check199 check200) (Cert.join check201 check202))))
end StarkGen.Bytecode.Payment.W1
