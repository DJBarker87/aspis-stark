import StarkGen.FiatShamir.Discharge.Passed
import StarkGen.FiatShamir.Discharge.Played
import StarkGen.FiatShamir.Discharge.SlotSample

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
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample (cfgOf d) I) := sample_exists d reg
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
variable (roots : GenRoots Bytes (GenRaw (genSchedule d reg fieldEnum)))
  (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins (cfgOf d) (geometry (cfgOf d) (depthOf d reg)) excluded)
  {i j : Fin N} {x p : Bytes} {b state next : Digest} {n : ℕ}

def PrefixAt (state : Digest) (n : ℕ) : Prop :=
  ∃ cs, Chain v state cs ∧ Passed d reg roots a w log cs n

variable (scope : Scope d)
include ok scope

theorem prefix_cell {cs : List (Cell X₀)} (s : Challenge d) (prev root : Digest)
    (prod : Produced v i x b) (hk : parse d fmt x = .ask s.stage s.num x prev root)
    (path : ToSeed d fmt log x cs) (past : Passed d reg roots a w log cs (rank s))
    (m : matchesFrame d reg roots a s (rootEntry v i x prev root))
    (coin : slotValue d reg (v.calls i).2 (v.noise i) w s) :
    PrefixAt d reg v roots a w b (rank s+1) := by
  let pre := logPrefix u v.offers v.calls d fmt i.val
  let pos : Pos Bytes X₀ := ⟨pre,x,prev,root,v.calls i⟩
  have atp := lift_at v prod.1
  have back := readBack_eq reg scope ok atp path
  rw [hk] at atp back
  refine ⟨cellAt v i x :: cs,⟨i,x,cs,prod,path,rfl⟩,?_⟩
  rw [cellAt,hk]
  exact passed_slot d reg past pos atp back m ((slot_sample d reg _ (v.noise i) w s).mpr coin)

theorem prefix_step (s : Challenge d) (prev root : Digest)
    (h : PrefixAt d reg v roots a w state (rank s)) (edge : Edge d state x)
    (prod : Produced v i x b) (hk : parse d fmt x = .ask s.stage s.num x prev root)
    (m : matchesFrame d reg roots a s (rootEntry v i x prev root))
    (coin : slotValue d reg (v.calls i).2 (v.noise i) w s) :
    PrefixAt d reg v roots a w b (rank s+1) := by
  obtain ⟨cs,c,past⟩ := h
  exact prefix_cell d reg v ok roots a w scope s prev root prod hk (chain_path v c edge) past m coin

omit ok scope in
theorem prefix_skip (h : PrefixAt d reg v roots a w state n) (edge : Edge d state x)
    (prod : Produced v i x b) {t : Test} {k : ℕ} {prev root : Digest}
    (hk : parse d fmt x = .ask t k x prev root)
    (avoid : ∀ s : Challenge d, ¬ (t = s.stage ∧ k = s.num)) :
    PrefixAt d reg v roots a w b n := by
  obtain ⟨cs,c,past⟩ := h
  refine ⟨_,chain_next v c edge prod,?_⟩
  rw [cellAt,hk]
  exact passed_tail d reg past _ _ _ _ _ _ _ (fun s _ => avoid s)

omit ok in
theorem prefix_advance (h : PrefixAt d reg v roots a w state n) (len : p.length ≤ 4)
    (hn : z.lookup (octets state ++ (2 :: p)) = some next) :
    PrefixAt d reg v roots a w next n := by
  have hf : isShort (octets state ++ (2 :: p)) := by
    unfold isShort
    rw [List.length_append,octets_length,List.length_cons,
      List.getElem?_append_right (le_of_eq (octets_length _)),octets_length]
    exact ⟨by omega,by omega,Or.inr rfl⟩
  obtain ⟨i,prod⟩ := produced_at v hn (by
    intro h
    have bad := h.2.2
    rw [List.getElem?_append_right (le_of_eq (octets_length _)),octets_length] at bad
    change some (2 : UInt8) = some 1 at bad
    contradiction)
  apply prefix_skip d reg v roots a w h (.advance _ _ len) prod (parse_short reg scope fmt hf)
  intro s
  cases s <;> simp [Slot.stage,Slot.num]

omit ok in
theorem prefix_init (h : PrefixAt d reg v roots a w state n)
    (hn : z.lookup (openingPrefix d ++ octets state) = some next) :
    PrefixAt d reg v roots a w next n := by
  have hs := scope.2.2.2.2
  simp only [s12, Bool.and_eq_true, separateInit, decide_eq_true_eq] at hs
  have hl : 37 < openingSize d := hs.2.1.1
  have hf : isOpening d (openingPrefix d ++ octets state) := by
    refine ⟨?_,List.take_left⟩
    simp [openingPrefix,openingSize,octets_length]
  obtain ⟨i,prod⟩ := produced_long v hn (by rw [hf.1]; omega)
  apply prefix_skip d reg v roots a w h (.init _) prod (parse_opening reg scope fmt hf)
  intro s
  cases s <;> simp [Slot.stage,Slot.num]

#print axioms prefix_cell
#print axioms prefix_step
#print axioms prefix_skip
#print axioms prefix_advance
#print axioms prefix_init
end StarkGen.FiatShamir.Discharge.Rust
