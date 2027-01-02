import StarkGen.FiatShamir.Discharge.ByteBound
import StarkGen.Bytecode.DeclaredPayment

/-! Byte verification for either seed format, including the built-in
mask and both declared layouts. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable (d : Description) (reg : Registered d)

theorem mode_transfer (scope : Scope d) (fmt : SeedFormat) (suffix : Option Declared.Layout)
    (valid : ModeValid d suffix) (magic : Bytes) (u : User) {L : ℕ}
    (t : Trace) (l : Log Bytes (GenRaw (genSchedule d reg fieldEnum)))
    (lift : GenLift d reg fmt fieldEnum u L t l)
    (ok : Clean (fun _ _ _ => False) l) (fail : modeFailure d reg fmt suffix magic t) :
    genWin d reg (weightsFor d reg suffix) (leafLayout d reg) (lineScan d reg)
      (submit d reg fmt) l := by
  obtain ⟨_,pub,proof,r,hr,miss⟩ := fail
  obtain ⟨roots,w,a,g,eq,aff,play,paths,_,decision⟩ :=
    accepts_mode d reg lift ok scope suffix valid hr
  have book := decoded_positions d reg lift ok roots a w scope play
  rw [eq] at miss
  exact win_of_receipt d reg lift ok (weightsFor d reg suffix) pub roots _ w a g aff
    book paths decision miss

theorem builtin_bound (scope : Scope d) (fmt : SeedFormat) (magic : Bytes)
    (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) :
    prob (event fun y : Words L => modeFailure d reg fmt none magic (byteRun u L [] y)) ≤
      genError d Q k L :=
  registered_non_interactive_decoded_verifier d reg scope fmt fieldEnum (packing d reg)
    (leafLayout d reg) (lineScan d reg) (dec d reg fmt) u fits _
    (mode_transfer d reg scope fmt none trivial magic u)

theorem declared_bound {a : Declared.Layout} (ha : Declared.Accepted d a)
    (fmt : SeedFormat) (magic : Bytes) (u : User) {L Q k : ℕ} (fits : ScheduleFits d fmt u L Q k) :
    prob (event fun y : Words L => modeFailure d reg fmt (some a) magic (byteRun u L [] y)) ≤
      genError d Q k L :=
  registered_non_interactive_decoded_declared d reg ha.scope fmt fieldEnum
    (Declared.placement reg a) (packing d reg) (leafLayout d reg) (lineScan d reg)
    (dec d reg fmt) u fits _ (mode_transfer d reg ha.scope fmt (some a) ha magic u)

theorem payment_bound (fmt : SeedFormat) (magic : Bytes) (u : User) {L : ℕ}
    (fits : ScheduleFits payD fmt u L 0 1) :
    prob (event fun y : Words L =>
      modeFailure payD payR fmt (some Payment.compact) magic (byteRun u L [] y)) < 1 / 2^133 :=
  lt_of_le_of_lt (declared_bound payD payR Payment.compact_registered fmt magic u fits)
    (pay2_single_bound (by simpa only [pay2_counts.2.2.2,zero_add,mul_one] using fits.1))

#print axioms mode_transfer
#print axioms builtin_bound
#print axioms declared_bound
#print axioms payment_bound
end StarkGen.FiatShamir.Discharge.Rust
