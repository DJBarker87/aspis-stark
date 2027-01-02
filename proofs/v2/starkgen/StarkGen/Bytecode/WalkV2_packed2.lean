import StarkGen.Bytecode.WalkV2_packed1
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def op42 : Instr := promote (.pma 199 0 183 18 19 20 21)
def hint42 : Cert.Hint := ⟨199, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s42 := Cert.save (Cert.next paymentV2 s41 op42) hint42
theorem check42 : Cert.Covers paymentV2 s41 [op42] s42 :=
  Cert.certify paymentV2 s41 op42 hint42 (Eq.refl true)

def op43 : Instr := promote (.pma 200 0 184 22 23 24 25)
def hint43 : Cert.Hint := ⟨200, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s43 := Cert.save (Cert.next paymentV2 s42 op43) hint43
theorem check43 : Cert.Covers paymentV2 s42 [op43] s43 :=
  Cert.certify paymentV2 s42 op43 hint43 (Eq.refl true)

def op44 : Instr := promote (.pack4 201 0 0 190 191)
def hint44 : Cert.Hint := ⟨201, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s44 := Cert.save (Cert.next paymentV2 s43 op44) hint44
theorem check44 : Cert.Covers paymentV2 s43 [op44] s44 :=
  Cert.certify paymentV2 s43 op44 hint44 (Eq.refl true)

def op45 : Instr := promote (.sub 202 200 201)
def hint45 : Cert.Hint := ⟨202, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2]], true⟩
def s45 := Cert.save (Cert.next paymentV2 s44 op45) hint45
theorem check45 : Cert.Covers paymentV2 s44 [op45] s45 :=
  Cert.certify paymentV2 s44 op45 hint45 (Eq.refl true)

def op46 : Instr := promote (.sum 203 [81, 110, 173])
def hint46 : Cert.Hint := ⟨203, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s46 := Cert.save (Cert.next paymentV2 s45 op46) hint46
theorem check46 : Cert.Covers paymentV2 s45 [op46] s46 :=
  Cert.certify paymentV2 s45 op46 hint46 (Eq.refl true)

def op47 : Instr := promote (.sum 204 [79, 82, 167])
def hint47 : Cert.Hint := ⟨204, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s47 := Cert.save (Cert.next paymentV2 s46 op47) hint47
theorem check47 : Cert.Covers paymentV2 s46 [op47] s47 :=
  Cert.certify paymentV2 s46 op47 hint47 (Eq.refl true)

def op48 : Instr := promote (.sum 205 [80, 104, 109, 169])
def hint48 : Cert.Hint := ⟨205, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s48 := Cert.save (Cert.next paymentV2 s47 op48) hint48
theorem check48 : Cert.Covers paymentV2 s47 [op48] s48 :=
  Cert.certify paymentV2 s47 op48 hint48 (Eq.refl true)

def op49 : Instr := promote (.sum 206 [171, 108, 172])
def hint49 : Cert.Hint := ⟨206, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s49 := Cert.save (Cert.next paymentV2 s48 op49) hint49
theorem check49 : Cert.Covers paymentV2 s48 [op49] s49 :=
  Cert.certify paymentV2 s48 op49 hint49 (Eq.refl true)

def op50 : Instr := promote (.add 207 206 105)
def hint50 : Cert.Hint := ⟨207, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s50 := Cert.save (Cert.next paymentV2 s49 op50) hint50
theorem check50 : Cert.Covers paymentV2 s49 [op50] s50 :=
  Cert.certify paymentV2 s49 op50 hint50 (Eq.refl true)

def op51 : Instr := promote (.add 208 207 203)
def hint51 : Cert.Hint := ⟨208, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s51 := Cert.save (Cert.next paymentV2 s50 op51) hint51
theorem check51 : Cert.Covers paymentV2 s50 [op51] s51 :=
  Cert.certify paymentV2 s50 op51 hint51 (Eq.refl true)

def op52 : Instr := promote (.add 209 208 204)
def hint52 : Cert.Hint := ⟨209, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s52 := Cert.save (Cert.next paymentV2 s51 op52) hint52
theorem check52 : Cert.Covers paymentV2 s51 [op52] s52 :=
  Cert.certify paymentV2 s51 op52 hint52 (Eq.refl true)

def op53 : Instr := promote (.add 210 209 205)
def hint53 : Cert.Hint := ⟨210, [[1, 1, 1, 1, 1, 1, 0, 0, 0, 0]], true⟩
def s53 := Cert.save (Cert.next paymentV2 s52 op53) hint53
theorem check53 : Cert.Covers paymentV2 s52 [op53] s53 :=
  Cert.certify paymentV2 s52 op53 hint53 (Eq.refl true)

def op54 : Instr := promote (.mul 211 155 206)
def hint54 : Cert.Hint := ⟨211, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s54 := Cert.save (Cert.next paymentV2 s53 op54) hint54
theorem check54 : Cert.Covers paymentV2 s53 [op54] s54 :=
  Cert.certify paymentV2 s53 op54 hint54 (Eq.refl true)

def op55 : Instr := promote (.mul 212 155 207)
def hint55 : Cert.Hint := ⟨212, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s55 := Cert.save (Cert.next paymentV2 s54 op55) hint55
theorem check55 : Cert.Covers paymentV2 s54 [op55] s55 :=
  Cert.certify paymentV2 s54 op55 hint55 (Eq.refl true)

def op56 : Instr := promote (.mul 213 155 208)
def hint56 : Cert.Hint := ⟨213, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s56 := Cert.save (Cert.next paymentV2 s55 op56) hint56
theorem check56 : Cert.Covers paymentV2 s55 [op56] s56 :=
  Cert.certify paymentV2 s55 op56 hint56 (Eq.refl true)

def op57 : Instr := promote (.mul 214 155 209)
def hint57 : Cert.Hint := ⟨214, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], true⟩
def s57 := Cert.save (Cert.next paymentV2 s56 op57) hint57
theorem check57 : Cert.Covers paymentV2 s56 [op57] s57 :=
  Cert.certify paymentV2 s56 op57 hint57 (Eq.refl true)

theorem block4 : Cert.Covers paymentV2 s41 (upgrade packed2) s57 :=
  (Cert.join (Cert.join (Cert.join (Cert.join check42 check43) (Cert.join check44 check45)) (Cert.join (Cert.join check46 check47) (Cert.join check48 check49))) (Cert.join (Cert.join (Cert.join check50 check51) (Cert.join check52 check53)) (Cert.join (Cert.join check54 check55) (Cert.join check56 check57))))
end StarkGen.Bytecode.Payment.W2
