import StarkGen.Bytecode.SeededKeys

/-! Slot zero draws the seed. Slots 1 to 3 derive the salt seeds. Later
slots supply cell counters, leaf salts and fresh coins for the second
oracle program. No derived seed is part of the emitted tape. -/
noncomputable section
namespace StarkGen.Zk.Prefix.Seeded
open Bytecode V2.ZK V2.ZK.Hybrid
open V2.Sound (M F)
open V2.Sound.RO (Digest radix reduce)
open scoped Classical V2.Sound.Concrete

abbrev Request := (Cell × Fin 256) ⊕ (Tree × Index)

structure Schedule (m : ℕ) where
  slot : Fin m → Option Request
  unique : ∀ i j r, slot i = some r → slot j = some r → i = j

variable {m : ℕ} (s : Schedule m)
abbrev Words (n : ℕ) := Labels n radix

def seedPin (j : Fin 4) : Fin (4+m) := ⟨j.val, by omega⟩
def branchPin (b : Tree) : Fin 4 := ⟨b.val+1, by omega⟩

def later (w : Words (4+m)) : Request → Packet
  | .inl (a,i) => .cell (w (seedPin 0)) a i
  | .inr (b,u) => .salt (w (seedPin (branchPin b))) u

def packet (i : Fin (4+m)) (w : Words (4+m)) : Option Packet :=
  if h : i.val < 4 then
    if z : i.val = 0 then none else some (.branch (w (seedPin 0)) ⟨i.val-1, by omega⟩)
  else (s.slot ⟨i.val-4,by omega⟩).map (later w)

theorem causal (i : Fin (4+m)) (w v : Words (4+m))
    (prev : ∀ j, j < i → w j = v j) : packet s i w = packet s i v := by
  unfold packet
  split
  · split
    · rfl
    · rw [prev (seedPin 0) (by simp only [seedPin,Fin.lt_def,Fin.val_zero]; omega)]
  · have eq : later w = later v := by
      funext r
      rcases r with ⟨a,k⟩|⟨b,u⟩ <;> simp only [later] <;>
        rw [prev _ (by simp only [seedPin,branchPin,Fin.lt_def,Fin.val_zero]; omega)]
    rw [eq]

theorem later_inj {w : Words (4+m)} (hw : Function.Injective w) :
    Function.Injective (later w) := by
  rintro (⟨a,i⟩|⟨b,u⟩) (⟨a',i'⟩|⟨b',u'⟩) h <;> simp only [later] at h
  · cases h; rfl
  · contradiction
  · contradiction
  · obtain ⟨e,rfl⟩ := Packet.salt.inj h
    have p := congrArg Fin.val (hw e)
    simp only [seedPin,branchPin,Nat.add_right_cancel_iff] at p
    rw [Fin.ext p]

theorem no_branch {w : Words (4+m)} (r : Request) (x : Digest) (b : Tree) :
    later w r ≠ .branch x b := by
  rcases r with ⟨_,_⟩|⟨_,_⟩ <;> simp [later]

theorem packet_unique (w : Words (4+m)) (hw : Function.Injective w)
    (i j : Fin (4+m)) (p : Packet) (a : packet s i w = some p)
    (b : packet s j w = some p) : i = j := by
  unfold packet at a b
  split at a <;> split at b
  · split at a <;> split at b <;> try contradiction
    have t := congrArg Fin.val (Packet.branch.inj ((Option.some.inj a).trans (Option.some.inj b).symm)).2
    apply Fin.ext; dsimp at t; omega
  · split at a
    · contradiction
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp b
    exact (no_branch r _ _ (Option.some.inj a).symm).elim
  · split at b
    · contradiction
    obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp a
    exact (no_branch r _ _ (Option.some.inj b).symm).elim
  · obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp b
    obtain rfl := later_inj hw e
    have eq := congrArg Fin.val (s.unique _ _ _ hr ht)
    apply Fin.ext; dsimp at eq; omega

def emit (w : Words (4+m)) : Words m := fun i => w (Fin.natAdd 4 i)

def batch : Lazy.Secret.Batch Bytes (Words m) radix (4+m) (Fin 4) where
  input i w := (packet s i w).map encode
  causal i x y h := congrArg _ (causal s i x y h)
  pin := seedPin
  field _ := label
  covers w i k h := by
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [label_encode]
    unfold packet at hp
    split at hp
    · split at hp
      · contradiction
      cases hp; exact ⟨0,rfl⟩
    · obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hp
      rcases r with ⟨a,i⟩|⟨b,u⟩
      · exact ⟨0,rfl⟩
      · exact ⟨branchPin b,rfl⟩
  separate w hw i j k a b := by
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp b
    rw [encode_inj e] at ht
    exact packet_unique s w hw i j p hp ht
  emit := emit
  blind := emit
  hidden j x y h := funext fun i => h _ (by
    intro e
    have := congrArg Fin.val e
    simp only [seedPin,Fin.val_natAdd] at this
    omega)
  check := seedPin
  same _ _ := rfl

#print axioms batch
end StarkGen.Zk.Prefix.Seeded
