import StarkGen.FiatShamir.Discharge.FrameRoute

/-! Following a framed absorption backwards, with the copy coordinates
anchored at the seed and the equality coordinates at semantic row five. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {N : ℕ} {u : User} {w : Words N} {i j : Fin N} {x y : Bytes} {a b : Digest}
  {d : Description} {fmt : SeedFormat} {e : Fin orderF ≃ F} {reg : Registered d}
  {z : Trace} {l : Log Bytes (GenRaw (genSchedule d reg e))}
variable (v : GenLift d reg fmt e u N z l)
  (ok : Clean (fun _ _ _ => False) l) (scope : Scope d)
variable {r start n : ℕ} {s : Digest} {p : Bytes}

private theorem sem_lower (d : Description) (r : ℕ) :
    (semStage d r).1.ctorIdx ≤ Test.ood.ctorIdx := by
  unfold semStage
  dsimp only
  split_ifs <;> simp only <;> decide

private theorem open_upper (r : ℕ) : Test.ood.ctorIdx < (openStage r).1.ctorIdx := by
  delta openStage
  split
  · change Test.ood.ctorIdx < Test.finalRounds.ctorIdx
    decide
  · split <;> decide

theorem semantic_tag (s : Digest) (hr : r < 96) (p : Bytes) :
    row (semanticInput s r p) = r := by
  have hd : (semanticInput s r p).drop 32 = [0,(160+r).toUInt8] ++ p := by
    rw [semanticInput,← octets_length s,List.drop_left]
  have h33 : (semanticInput s r p)[33]? = some (160+r).toUInt8 := by
    have := congrArg (fun x : Bytes => x[1]?) hd
    simp only [List.getElem?_drop] at this
    exact this
  unfold row
  rw [h33,Option.getD_some,show (160+r).toUInt8.toNat = 160+r from Nat.mod_eq_of_lt (by omega)]
  omega

theorem back_equality (hf : semFramed d x 5) : BackTo v i i x 5 0 := by
  refine ⟨le_rfl,fun m h _ => ?_⟩
  rw [genBack,ite_eq_right (not_not.mpr hf)]
  rfl

include ok scope

theorem back_seed (hs : isSeed d fmt x) (seed : Produced v j x s)
    (frame : Produced v i (semanticInput s 0 p) a)
    (hf : semFramed d (semanticInput s 0 p) 0) :
    BackTo v j i (semanticInput s 0 p) 0 0 := by
  have lt := edge_order v ok scope seed frame (.semantic _ _ _ hf)
  refine ⟨lt.le,fun m h le => ?_⟩
  rw [genBack,ite_eq_right (not_not.mpr hf),ite_eq_left rfl]
  have hd : digest (semanticInput s 0 p) 0 = s := digest_append _ _
  rw [hd,producer_at v ok seed.1 seed.2.1 seed.2.2 m h (by omega)]
  simp only [Option.bind_eq_bind,Option.bind_some,parse_seed reg scope fmt hs]

theorem back_next {k : Fin N} (prev : Produced v k x b) (path : BackTo v j k x start n)
    (adv : z.lookup (octets b ++ [2]) = some s)
    (frame : Produced v i (semanticInput s (start+n+1) p) a)
    (hf : semFramed d (semanticInput s (start+n+1) p) (start+n+1)) :
    BackTo v j i (semanticInput s (start+n+1) p) start (n+1) := by
  obtain ⟨t,pt⟩ := advanced v adv
  have kt := edge_order v ok scope prev pt (.advance _ [] (by simp))
  have ti := edge_order v ok scope pt frame (.semantic _ _ _ hf)
  refine ⟨path.1.trans (kt.trans ti).le,fun m h le => ?_⟩
  have hd : digest (semanticInput s (start+n+1) p) 0 = s := digest_append _ _
  have drop : (octets b ++ [2]).drop 32 = [2] := by rw [← octets_length b,List.drop_left]
  rw [genBack,ite_eq_right (not_not.mpr hf),hd,producer_at v ok pt.1 pt.2.1 pt.2.2 m h (by omega)]
  simp only [Option.bind_eq_bind,Option.bind_some,drop,ne_eq,not_true_eq_false,ite_false,digest_append,
    producer_at v ok prev.1 prev.2.1 prev.2.2 m h (by omega)]
  exact path.2 m h (by omega)

omit scope in
theorem semantic_located (hr : r < 96) (hf : semFramed d (semanticInput s r p) r)
    (frame : Produced v i (semanticInput s r p) a)
    (path : if r ≤ 3 then BackTo v j i (semanticInput s r p) 0 r
      else if 6 ≤ r ∧ r ≤ d.shape.n+4 then BackTo v j i (semanticInput s r p) 5 (r-5)
      else j = i) : Located v j a false r 0 := by
  have ji : j ≤ i := by split_ifs at path <;> first | exact path.1 | exact path.le
  refine ⟨i,_,frame,ji,?_⟩
  intro m hm lt k fuel pos hk
  have kz : k = 0 := hk.resolve_right (by simp)
  subst k
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hn : (semanticInput s r p).drop 32 ≠ [2] := by
      rw [semanticInput,← octets_length s,List.drop_left]
      simp
    rw [genLocate,producer_at v ok frame.1 frame.2.1 frame.2.2 m hm lt]
    simp only [Option.bind_eq_bind,Option.bind_some,hn,ite_false,semantic_tag s hr,hf,ite_true,
      ne_eq,not_true_eq_false,Nat.add_zero]
    split_ifs at path ⊢ <;> first
      | exact congrArg (fun i : Fin N => some (i.val,false,r,0)) path.symm
      | rw [path.2 m hm lt]; rfl

theorem opening_located (hr : r < 96) (hm : openShape d r = some p.length)
    (frame : Produced v i (absorbInput s r p) a) : Located v i a true r 0 := by
  have hf := absorb_openFramed d s r hr p hm
  have hs : ¬ semFramed d (absorbInput s r p) r := by
    intro h
    have eq := (Key.ask.inj ((parse_semFramed reg scope fmt h).symm.trans
      (parse_openFramed reg scope fmt hf))).1
    exact (Nat.not_lt.mpr (sem_lower d r)) (eq.symm ▸ open_upper r)
  refine ⟨i,_,frame,le_rfl,?_⟩
  intro m h lt k fuel pos hk
  cases fuel with
  | zero => omega
  | succ fuel =>
    have hn : (absorbInput s r p).drop 32 ≠ [2] := by rw [absorb_drop]; simp
    have stop : ¬ (k ≠ 0 ∧ r ≠ 34) := by rcases hk with hk|hk <;> tauto
    rw [genLocate,producer_at v ok frame.1 frame.2.1 frame.2.2 m h lt]
    simp only [Option.bind_eq_bind,Option.bind_some,hn,ite_false,absorb_row s r hr,hs,hf,ite_true,
      stop,Nat.add_zero]

#print axioms back_seed
#print axioms back_next
#print axioms semantic_located
#print axioms opening_located
end StarkGen.FiatShamir.Discharge.Rust
