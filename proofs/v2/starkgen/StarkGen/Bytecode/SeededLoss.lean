import StarkGen.Bytecode.SeededCampaign

/-! Padded oracle budgets for the implicit-half layouts. The two oracle
read counts stay explicit at each history. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

def labels (l : ℕ) := 9*l + 512
def slots (b l : ℕ) := number b * 256 + 3*l + (6*l+1024)

def padded {b l : ℕ} (hb : b ≤ 253) (hl : l ≤ 2^32) : Schedule (slots b l) :=
  schedule hb hl (6*l+1024)

theorem residue : radix % orderF = 381116250383543610507298442165971595567872 := by decide

theorem atom_exact : V2.Sound.atom = (2535301206359416914826800145153 : ℚ) / 2^256 := by
  unfold V2.Sound.atom V2.Sound.base
  have e : ⌈(2:ℚ)^256 / (2^31 - 1)^5⌉₊ = 2535301206359416914826800145153 := by
    apply (Nat.ceil_eq_iff (by decide)).mpr; norm_num
  rw [e]; norm_num

/-- A and T are the prior and suffix read budgets. The final term is the
generic two-repetition bound, even when the circuit has no links. -/
def price (A T privateSq publicSq slots cells : ℕ) : ℝ :=
  (((privateSq + 4*(A+T) : ℕ) : ℝ) / 2^256 +
    ((publicSq + slots*(A+T) : ℕ) : ℝ) / 2^256 +
    cells * ((381116250383543610507298442165971595567872 : ℝ) / 2^256)^256) +
    2 * (2535301206359416914826800145153 / 2^256)

variable {d : Description} (A T : ℕ)

theorem exact_loss (b l : ℕ) (nc : cells d = number b) (nl : (cfgOf d).links = 0) :
    loss d (4+slots b l) 4 T (labels l) (slots b l) A T orderF =
    price A T ((4+slots b l)^2+4) ((labels l)^2) (slots b l) (number b) := by
  unfold loss price rejected
  rw [residue,atom_exact,nc,nl]
  simp only [radix,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,mul_zero,zero_add,mul_one,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  rw [sq,sq,Nat.mul_add 4 1,mul_one,← Nat.add_assoc]

theorem fibonacci (nc : cells d = 4094) (nl : (cfgOf d).links = 0) :
    loss d 19923460 4 T 18874880 19923456 A T orderF =
    price A T 396944258371604 356261095014400 19923456 4094 :=
  exact_loss A T 2 2097152 nc nl

theorem chain (nc : cells d = 16869) (nl : (cfgOf d).links = 0) :
    loss d 23193860 4 T 18874880 23193856 A T orderF =
    price A T 537955141699604 356261095014400 23193856 16869 :=
  exact_loss A T 27 2097152 nc nl

theorem allowlist (nc : cells d = 16869) (nl : (cfgOf d).links = 0) :
    loss d 42068228 4 T 37749248 42068224 A T orderF =
    price A T 1769735807059988 1425005724565504 42068224 16869 :=
  exact_loss A T 27 4194304 nc nl

#print axioms padded
#print axioms exact_loss
#print axioms fibonacci
#print axioms chain
#print axioms allowlist
end StarkGen.Zk.Prefix.Seeded
