import StarkGen.FiatShamir.Discharge.Certified
import StarkGen.FiatShamir.Discharge.ChainBounds
import StarkGen.FiatShamir.Discharge.PreimageBounds
import StarkGen.FiatShamir.Discharge.RangeCheckBounds
import StarkGen.FiatShamir.Discharge.ClaimBounds
import StarkGen.FiatShamir.Discharge.AllowlistBounds

namespace StarkGen.FiatShamir.Discharge.Fixtures
set_option exponentiation.threshold 512

theorem Chain.certified128 : Certified Chain.d 14037 :=
  certificate Chain.registered.1 Chain.registered.2 _ (geometry_eq Chain.d rfl rfl)
    1736 22 _ rfl rfl (by decide) (by unfold millionths; decide)

theorem Preimage.certified128 : Certified Preimage.d 205793 :=
  certificate Preimage.registered.1 Preimage.registered.2 _ (geometry_eq Preimage.d rfl rfl)
    1312 22 _ rfl rfl (by decide) (by unfold millionths; decide)

theorem RangeCheck.certified128 : Certified RangeCheck.d 205808 :=
  certificate RangeCheck.registered.1 RangeCheck.registered.2 _ (geometry_eq RangeCheck.d rfl rfl)
    1330 22 _ rfl rfl (by decide) (by unfold millionths; decide)

theorem Claim.certified128 : Certified Claim.d 205833 :=
  certificate Claim.registered.1 Claim.registered.2 _ (geometry_eq Claim.d rfl rfl)
    1316 22 _ rfl rfl (by decide) (by unfold millionths; decide)

theorem Allowlist.certified128 : Certified Allowlist.d 205803 :=
  certificate Allowlist.registered.1 Allowlist.registered.2 _ (geometry_eq Allowlist.d rfl rfl)
    1312 22 _ rfl rfl (by decide) (by unfold millionths; decide)

#print axioms Chain.certified128
#print axioms Preimage.certified128
#print axioms RangeCheck.certified128
#print axioms Claim.certified128
#print axioms Allowlist.certified128
end StarkGen.FiatShamir.Discharge.Fixtures
