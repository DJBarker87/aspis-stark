import StarkGen.FiatShamir.Discharge.Visible

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain
open V2.Sound.IOP.Sequential (causal)
open V2.Sound.RO.Exchange (Cell)
open V2.Sound.RO.Exchange.Strict.Sequential (readF foldRound quad)

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
local notation "SlotD" => Challenge d
local notation "CoinsD" => StarkGen.IOP.Coins c D₀ excluded

def Positioned (roots : GenRoots Bytes X₀) (a : Test → ℕ → Bytes) (w : CoinsD)
    (log : Log Bytes X₀) (s : SlotD) : Prop :=
  ∃ p : Pos Bytes X₀, At log p.pre (s.key p) p.ans ∧
    CoinsAt d reg (genGrouped (packing d reg)) s p.ans.2 w ∧
    Visible d reg roots a w (⟨p.pre,s.key p,Classical.arbitrary _⟩ :: readBack p.pre (s.key p)) s

def Passed (roots : GenRoots Bytes X₀) (a : Test → ℕ → Bytes) (w : CoinsD)
    (log : Log Bytes X₀) (cs : List (Cell X₀)) (n : ℕ) : Prop :=
  ∀ s : SlotD, rank s < n →
    Seen d reg roots a w cs s True ∧ Positioned d reg roots a w log s

theorem passed_tail {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {log : Log Bytes X₀} {cs : List (Cell X₀)} {n : ℕ}
    (h : Passed d reg roots a w log cs n) (pre : Log Bytes X₀) (t : Test) (j : ℕ)
    (p : Bytes) (prev root : Digest) (ans : Answer X₀)
    (avoid : ∀ s : SlotD, rank s < n → ¬ (t = s.stage ∧ j = s.num)) :
    Passed d reg roots a w log (⟨pre,.ask t j p prev root,ans⟩ :: cs) n := by
  intro s hs
  obtain ⟨⟨x,hx,m,hc⟩,pos⟩ := h s hs
  exact ⟨⟨x,by rw [frame,ite_eq_right (avoid s hs),hx],m,hc⟩,pos⟩

theorem passed_slot {roots : GenRoots Bytes X₀} {a : Test → ℕ → Bytes} {w : CoinsD}
    {log : Log Bytes X₀} {cs : List (Cell X₀)} {s : SlotD}
    (h : Passed d reg roots a w log cs (rank s)) (p : Pos Bytes X₀)
    (atp : At log p.pre (s.key p) p.ans)
    (back : readBack p.pre (s.key p) = cs)
    (m : matchesFrame d reg roots a s ⟨p.pre,p.prev,p.root,p.payload,p.ans⟩)
    (coin : CoinsAt d reg (genGrouped (packing d reg)) s p.ans.2 w) :
    Passed d reg roots a w log (⟨p.pre,s.key p,p.ans⟩ :: cs) (rank s+1) := by
  have prior (ans : Answer X₀) :
      Passed d reg roots a w log (⟨p.pre,s.key p,ans⟩ :: cs) (rank s) :=
    passed_tail d reg h _ _ _ _ _ _ _ fun t lt eq =>
      lt.ne (congrArg rank (slot_eq eq.1 eq.2).symm)
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt|eq
  · exact prior p.ans t lt
  obtain rfl := rank_inj reg eq
  refine ⟨⟨_,frame_here _ _ p cs,m,fun _ => coin⟩,p,atp,coin,?_⟩
  rw [back]
  intro j hj
  rcases hj.lt_or_eq with lt|eq
  · obtain ⟨⟨x,hx,hm,hc⟩,_⟩ := prior (Classical.arbitrary _) j lt
    exact ⟨x,hx,hm,fun _ => hc trivial⟩
  obtain rfl := rank_inj reg eq
  let dummy := {p with ans := Classical.arbitrary _}
  exact ⟨_,frame_here _ _ dummy cs,m,fun lt => (lt.ne rfl).elim⟩

#print axioms passed_tail
#print axioms passed_slot
end StarkGen.FiatShamir.Discharge.Rust
