import StarkGen.Bytecode.WalkV1_packed15
import StarkGen.Bytecode.Upgrade
import StarkGen.Bytecode.Restore
import StarkGen.Bytecode.WalkCertificate

-- Checked by payment_walk.py against the hints and PaymentData.
namespace StarkGen.Bytecode.Payment.W1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem middleWalk : Cert.Covers payment_description s10 packed s252 :=
  (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join (Cert.join block2 block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15) block16) block17)
def saved := Cert.restore s10 s252
theorem middleSaved : Cert.Covers payment_description s10 packed saved :=
  Cert.restored middleWalk (Eq.refl true)

-- selsum block
def op253 : Instr := .selsum 439 0 79 143
def hint253 : Cert.Hint := ⟨439, [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1]], false⟩
def s253 := Cert.save (Cert.next payment_description saved op253) hint253
theorem check253 : Cert.Covers payment_description saved [op253] s253 :=
  Cert.certify payment_description saved op253 hint253 (Eq.refl true)

def op254 : Instr := .ldchs 440 0 4
def hint254 : Cert.Hint := ⟨440, (List.replicate 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), false⟩
def s254 := Cert.save (Cert.next payment_description s253 op254) hint254
theorem check254 : Cert.Covers payment_description s253 [op254] s254 :=
  Cert.certify payment_description s253 op254 hint254 (Eq.refl true)

-- logup block
def op255 : Instr := .logup 444 0 2 79 143 439 [⟨440, 441, 77⟩,
  ⟨442, 443, 78⟩]
def hint255 : Cert.Hint := ⟨444, (List.replicate 2 [18, 18, 18, 18, 18, 18, 18, 18, 18, 18]), false⟩
def s255 := Cert.save (Cert.next payment_description s254 op255) hint255
theorem check255 : Cert.Covers payment_description s254 [op255] s255 :=
  Cert.certify payment_description s254 op255 hint255 (Eq.refl true)

theorem block18 : Cert.Covers payment_description saved lookup s255 :=
  (Cert.join (Cert.join check253 check254) check255)
end StarkGen.Bytecode.Payment.W1
