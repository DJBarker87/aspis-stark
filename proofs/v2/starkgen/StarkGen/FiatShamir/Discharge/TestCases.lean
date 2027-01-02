import StarkGen.FiatShamir.Discharge.TestVerifier

/-! Differential TEST (not a theorem). Both the Lean executable companion and
the Rust release verifier (`prove_air verify`) read the same AIR, public-input
and proof bytes for three modes:
  1. Ordinary (disabled mask): `fib_n10_b13_q21` + 5 mutations
  2. Declared compact mask: `payment_v2_compact` (`Payment.compact`) + 5 mutations
  3. Built-in prefix mask: `masked_fib_n10_b13_q21` (`d.masked = true`) + 5 mutations -/
open StarkGen.Bytecode
namespace StarkGen.FiatShamir.Discharge.Executable

def maskedFib (n b q : ℕ) : Description :=
  let base := Fibonacci.vector n b q
  { base with
    version := 2
    masked := true
    shape := { base.shape with nC2 := 2 }
    protocol := { base.protocol with maskCol := 4 }
    code := base.code.map fun
      | .rowsel 7 _ => .rowsel 7 (2 ^ (n - 1) - 1)
      | i => i }

private def readBytes (path : String) : IO Bytes := do
  return (← IO.FS.readBinFile ("StarkGen/FiatShamir/Discharge/" ++ path)).data.toList

private def check (label : String) (d : Description)
    (suffix : Option Declared.Layout) (air pub proof : Bytes)
    (expected : Bool) : IO Unit := do
  let magic := Rust.slice air (48 + V2.Sound.RO.Exchange.Payload.word air 16 + 25) 8
  let id := digest (sha256 air) 0
  let hash : Rust.Hash := fun x => some (digest (sha256 x) 0)
  let ok := (modeInner d (.bound id) suffix magic [pub] proof hash).isSome
  let verdict := s!"{label} {ok}"
  IO.println verdict
  if let some path ← IO.getEnv "STARK_TEST_RESULTS" then
    IO.FS.withFile path .append fun file => file.putStrLn verdict
  unless ok == expected do throw (IO.userError s!"disagreement on {label}")

#eval show IO Unit from do
  -- 1. Ordinary (disabled mask): Fibonacci (10, 13, 21)
  let dFib := Fibonacci.vector 10 13 21
  let airFib ← readBytes "fixtures/fibonacci"
  let pubFib ← readBytes "fixtures/fibonacci.public"
  let proofFib ← readBytes "fixtures/fibonacci.proof"
  check "fib_n10_b13_q21" dFib none airFib pubFib proofFib true
  for k in [0, 9, 4, 1, 32] do
    let pos := (k * 104729) % proofFib.length
    let bit := (1 : UInt8) <<< (k % 8).toUInt8
    check s!"fib-flip-{k}" dFib none airFib pubFib (proofFib.modify pos (· ^^^ bit)) false

  -- 2. Declared compact mask: Payment v2 (`Payment.compact`)
  let airPay ← readBytes "fixtures/payment-compact.air"
  let pubPay ← readBytes "fixtures/payment-compact.public"
  let proofPay ← readBytes "fixtures/payment-compact.proof"
  check "payment_v2_compact" Payment.paymentV2 (some Payment.compact) airPay pubPay proofPay true
  for (tag, pos, bit) in [("header", 0, (1 : UInt8)), ("semantic", 1000, 2),
      ("opening", 10000, 4), ("merkle", 40000, 8), ("geometry", proofPay.length - 40, 16)] do
    check s!"pay-flip-{tag}" Payment.paymentV2 (some Payment.compact) airPay pubPay
      (proofPay.modify pos (· ^^^ bit)) false

  -- 3. Built-in prefix mask: Masked Fibonacci (10, 13, 21)
  let dMFib := maskedFib 10 13 21
  let airMFib ← readBytes "fixtures/masked-fib.air"
  let pubMFib ← readBytes "fixtures/masked-fib.public"
  let proofMFib ← readBytes "fixtures/masked-fib.proof"
  check "masked_fib_n10_b13_q21" dMFib none airMFib pubMFib proofMFib true
  for (tag, pos, bit) in [("header", 0, (1 : UInt8)), ("semantic", 1000, 2),
      ("opening", 10000, 4), ("merkle", 40000, 8), ("geometry", proofMFib.length - 40, 16)] do
    check s!"mfib-flip-{tag}" dMFib none airMFib pubMFib
      (proofMFib.modify pos (· ^^^ bit)) false

end StarkGen.FiatShamir.Discharge.Executable
