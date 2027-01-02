import StarkGen.Bytecode.PaymentFrame
import StarkGen.Bytecode.Upgrade

namespace StarkGen.Bytecode.Payment.Fusion
local notation "pay" => payment_description
variable {E : Type} [Field E]

/-- Register 173 is dead in the optimised program. -/
structure Same (s t : State E) : Prop where
  regs : ∀ r : ℕ, r ≠ 173 → s.regs r = t.regs r
  cs : s.cs = t.cs
  ss : s.ss = t.ss

def independent (i : Instr) : Bool :=
  noLookup i && !(reads pay i).contains 173

private def tagsExcept : ScopeWalk' :=
  { ScopeWalk'.init with tag := fun r => if r = 173 then .dirty else .clean }

variable (reg : Registered pay) (e : Env E) {s t : State E}

include reg in
theorem ordinary (i : Instr) (hi : independent i = true) (h : Same s t) :
    Same (step pay e s i) (step pay e t i) := by
  have hn : 173 ∉ reads pay i := by simpa [independent] using
    (show (!(reads pay i).contains 173) = true by
      simp only [independent,Bool.and_eq_true] at hi; exact hi.2)
  have clean : ∀ x ∈ reads pay i, (tagsExcept.tag x).isClean pay = true := by
    intro x hx
    have ne : x ≠ 173 := fun eq => hn (eq ▸ hx)
    simp [tagsExcept,ne,Tag.isClean]
  have nt : noLookup i = true := by simp only [independent,Bool.and_eq_true] at hi; exact hi.1
  constructor
  · intro r hr
    by_cases hw : r ∈ writes i
    · refine step_agree pay (fun _ => True) (fun _ => True) True (fun _ => ⟨fun _ => trivial,
        fun _ _ => trivial⟩) tagsExcept e e ⟨rfl,rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩
        s t ?_ i ?_ (valid_rowSets reg.1) (valid_tables reg.1) r hw ?_
      · intro x hx
        apply h.regs
        rintro rfl
        exact (show False from hx)
      · cases i <;> trivial
      · cases i <;> first | exact clean | trivial | exact Or.inr trivial
    · rw [step_frame _ _ _ _ _ hw,step_frame _ _ _ _ _ hw,h.regs r hr]
  · rw [cs_step,cs_step]
    cases i <;> try exact h.cs
    case emit a =>
      have ha : a ≠ 173 := by simpa [reads,eq_comm] using hn
      change s.cs ++ [s.regs a] = t.cs ++ [t.regs a]
      rw [h.cs,h.regs a ha]
  · rw [ss_step,ss_step]
    cases i <;> try exact h.ss
    case emitsum a =>
      have ha : a ≠ 173 := by simpa [reads,eq_comm] using hn
      change s.ss ++ [s.regs a] = t.ss ++ [t.regs a]
      rw [h.ss,h.regs a ha]

def gated : Instr := .sum 203 [81,110,173]

structure Live (e : Env E) (s t : State E) extends Same s t where
  sel : s.regs 173 = if e.bit 0 then t.regs 107 else 0

theorem fuse (h : Live e s t) :
    Live e (step pay e s gated) (step pay e t (promote gated)) := by
  have key : s.regs 81 + (s.regs 110 + (s.regs 173 + 0)) =
      t.regs 81 + (t.regs 110 + ((if e.bit 0 then t.regs 107 else 0) + 0)) := by
    rw [h.regs 81 (by omega),h.regs 110 (by omega),h.sel]
  constructor
  · refine ⟨?_,h.cs,h.ss⟩
    intro r hr
    simp only [gated,promote,step,State.set,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,gateOpen,sref,Nat.cast_one,one_mul,ite_true,key,Function.update_apply]
    split
    · rfl
    · exact h.regs _ hr
  · simpa only [gated, promote, step,State.set,Function.update_of_ne (by decide : 173 ≠ 203),
      Function.update_of_ne (by decide : 107 ≠ 203)] using h.sel

def allowed (i : Instr) : Bool :=
  (match i with
   | .sum 203 xs => xs == [81,110,173]
   | _ => independent i) &&
  !(writes i).contains 173 && !(writes i).contains 107

include reg in
theorem advance (i : Instr) (hi : allowed i = true) (h : Live e s t) :
    Live e (step pay e s i) (step pay e t (promote i)) := by
  simp only [allowed,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem] at hi
  by_cases special : i = gated
  · subst i; exact fuse e h
  have good : independent i = true ∧ step pay e t (promote i) = step pay e t i := by
    have h₀ := hi.1.1
    cases i <;> try exact ⟨h₀,rfl⟩
    case linc => exact ⟨h₀,lanes_linc _ _ _ _ _⟩
    case sum n xs =>
      by_cases hn : n = 203
      · subst n
        have eq : xs = [81,110,173] := beq_iff_eq.mp h₀
        subst xs
        exact False.elim (special rfl)
      · simp [hn,promote] at h₀ ⊢
        exact h₀
  rw [good.2]
  refine ⟨ordinary reg e i good.1 h.toSame,?_⟩
  have a : 173 ∉ writes i := by simpa using hi.1.2
  have b : 107 ∉ writes i := by simpa using hi.2
  rw [step_frame _ _ _ _ _ a,step_frame _ _ _ _ _ b,h.sel]

include reg in
theorem block (xs : List Instr) (hx : xs.all allowed = true) (h : Live e s t) :
    Live e (xs.foldl (step pay e) s) ((upgrade xs).foldl (step pay e) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons i xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hx
    have keep : upgrade (i::xs) = promote i :: upgrade xs := by
      have keepI : ((fun | Instr.sel 173 .. => false | _ => true) i) = true := by
        cases i <;> try rfl
        case sel n p a b =>
          have hn : n ≠ 173 := by
            rintro rfl
            simp [allowed,writes] at hx
          simp [hn]
      unfold upgrade
      exact congrArg (List.map promote) (List.filter_cons_of_pos (l := xs) (p := fun | Instr.sel 173 .. => false | _ => true) (a := i) keepI)
    rw [keep]
    exact ih hx.2 (advance reg e i hx.1 h)

def remainder := packed.drop 7

set_option maxRecDepth 4096 in
theorem good : remainder.all allowed = true := by
  change ((packed0.drop 7) ++ packed1 ++ packed2 ++ packed3 ++ packed4 ++ packed5 ++ packed6 ++
    packed7 ++ packed8 ++ packed9 ++ packed10 ++ packed11 ++ packed12 ++ packed13 ++ packed14 ++
    packed15).all allowed = true
  simp only [List.all_append,Bool.and_eq_true]
  repeat' constructor

include reg in
theorem packed_eq : Same (middle e) (packedV2.foldl (step pay e) (start e)) := by
  have h : packed = packed.take 7 ++ remainder := (List.take_append_drop _ _).symm
  unfold middle packedV2
  rw [h,upgrade_append,List.foldl_append,List.foldl_append]
  refine (block reg e remainder good ?_).toSame
  let q := (packed.take 6).foldl (step pay e) (start e)
  change Live e (step pay e q (.sel 173 0 107 0)) q
  refine ⟨⟨fun r hr => Function.update_of_ne hr _ _,rfl,rfl⟩,?_⟩
  have z : q.regs 0 = 0 := by rfl
  simp only [step, State.set, Function.update_self,z]

#print axioms packed_eq
end StarkGen.Bytecode.Payment.Fusion
