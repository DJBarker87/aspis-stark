import StarkGen.Bytecode.WalkV1_packed1
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op43 : Instr := .pma 199 0 183 18 19 20 21
def hint43 : Cert.Hint := ⟨199, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s43 := Cert.save (Cert.next payment_description s42 op43) hint43
theorem check43 : Cert.Covers payment_description s42 [op43] s43 :=
  Cert.certify payment_description s42 op43 hint43 (Eq.refl true)

def op44 : Instr := .pma 200 0 184 22 23 24 25
def hint44 : Cert.Hint := ⟨200, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s44 := Cert.save (Cert.next payment_description s43 op44) hint44
theorem check44 : Cert.Covers payment_description s43 [op44] s44 :=
  Cert.certify payment_description s43 op44 hint44 (Eq.refl true)

def op45 : Instr := .pack4 201 0 0 190 191
def hint45 : Cert.Hint := ⟨201, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s45 := Cert.save (Cert.next payment_description s44 op45) hint45
theorem check45 : Cert.Covers payment_description s44 [op45] s45 :=
  Cert.certify payment_description s44 op45 hint45 (Eq.refl true)

def op46 : Instr := .sub 202 200 201
def hint46 : Cert.Hint := ⟨202, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s46 := Cert.save (Cert.next payment_description s45 op46) hint46
theorem check46 : Cert.Covers payment_description s45 [op46] s46 :=
  Cert.certify payment_description s45 op46 hint46 (Eq.refl true)

def op47 : Instr := .sum 203 [81, 110, 173]
def hint47 : Cert.Hint := ⟨203, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s47 := Cert.save (Cert.next payment_description s46 op47) hint47
theorem check47 : Cert.Covers payment_description s46 [op47] s47 :=
  Cert.certify payment_description s46 op47 hint47 (Eq.refl true)

def op48 : Instr := .sum 204 [79, 82, 167]
def hint48 : Cert.Hint := ⟨204, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s48 := Cert.save (Cert.next payment_description s47 op48) hint48
theorem check48 : Cert.Covers payment_description s47 [op48] s48 :=
  Cert.certify payment_description s47 op48 hint48 (Eq.refl true)

def op49 : Instr := .sum 205 [80, 104, 109, 169]
def hint49 : Cert.Hint := ⟨205, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s49 := Cert.save (Cert.next payment_description s48 op49) hint49
theorem check49 : Cert.Covers payment_description s48 [op49] s49 :=
  Cert.certify payment_description s48 op49 hint49 (Eq.refl true)

def op50 : Instr := .sum 206 [171, 108, 172]
def hint50 : Cert.Hint := ⟨206, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s50 := Cert.save (Cert.next payment_description s49 op50) hint50
theorem check50 : Cert.Covers payment_description s49 [op50] s50 :=
  Cert.certify payment_description s49 op50 hint50 (Eq.refl true)

def op51 : Instr := .add 207 206 105
def hint51 : Cert.Hint := ⟨207, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s51 := Cert.save (Cert.next payment_description s50 op51) hint51
theorem check51 : Cert.Covers payment_description s50 [op51] s51 :=
  Cert.certify payment_description s50 op51 hint51 (Eq.refl true)

def op52 : Instr := .add 208 207 203
def hint52 : Cert.Hint := ⟨208, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s52 := Cert.save (Cert.next payment_description s51 op52) hint52
theorem check52 : Cert.Covers payment_description s51 [op52] s52 :=
  Cert.certify payment_description s51 op52 hint52 (Eq.refl true)

def op53 : Instr := .add 209 208 204
def hint53 : Cert.Hint := ⟨209, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s53 := Cert.save (Cert.next payment_description s52 op53) hint53
theorem check53 : Cert.Covers payment_description s52 [op53] s53 :=
  Cert.certify payment_description s52 op53 hint53 (Eq.refl true)

def op54 : Instr := .add 210 209 205
def hint54 : Cert.Hint := ⟨210, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s54 := Cert.save (Cert.next payment_description s53 op54) hint54
theorem check54 : Cert.Covers payment_description s53 [op54] s54 :=
  Cert.certify payment_description s53 op54 hint54 (Eq.refl true)

def op55 : Instr := .mul 211 155 206
def hint55 : Cert.Hint := ⟨211, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s55 := Cert.save (Cert.next payment_description s54 op55) hint55
theorem check55 : Cert.Covers payment_description s54 [op55] s55 :=
  Cert.certify payment_description s54 op55 hint55 (Eq.refl true)

def op56 : Instr := .mul 212 155 207
def hint56 : Cert.Hint := ⟨212, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s56 := Cert.save (Cert.next payment_description s55 op56) hint56
theorem check56 : Cert.Covers payment_description s55 [op56] s56 :=
  Cert.certify payment_description s55 op56 hint56 (Eq.refl true)

def op57 : Instr := .mul 213 155 208
def hint57 : Cert.Hint := ⟨213, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s57 := Cert.save (Cert.next payment_description s56 op57) hint57
theorem check57 : Cert.Covers payment_description s56 [op57] s57 :=
  Cert.certify payment_description s56 op57 hint57 (Eq.refl true)

def op58 : Instr := .mul 214 155 209
def hint58 : Cert.Hint := ⟨214, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s58 := Cert.save (Cert.next payment_description s57 op58) hint58
theorem check58 : Cert.Covers payment_description s57 [op58] s58 :=
  Cert.certify payment_description s57 op58 hint58 (Eq.refl true)

theorem block4 : Cert.Covers payment_description s42 packed2 s58 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check43 check44) (Cert.join check45 check46)) (Cert.join (Cert.join check47 check48) (Cert.join check49 check50))) (Cert.join (Cert.join (Cert.join check51 check52) (Cert.join check53 check54)) (Cert.join (Cert.join check55 check56) (Cert.join check57 check58))))
end StarkGen.Bytecode.Payment.W1
