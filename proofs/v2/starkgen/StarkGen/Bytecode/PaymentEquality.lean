import StarkGen.Bytecode.PaymentExecution
import StarkGen.Bytecode.PaymentRegistered
import StarkGen.Bytecode.Equations

noncomputable section
open scoped Classical
namespace StarkGen.Bytecode.Payment
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
local notation "pay" => payment_description
local notation "cfg" => cfgOf payment_description
variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

theorem payment_column (i : ℕ) (hi : i < 24) : laneCol paymentV2 i = laneCol pay i := by
  unfold laneCol logupRec
  rw [(Cert.result W1.certified).2.2,(Cert.result W2.certified).2.2]
  have h : (List.range 24).all (fun j =>
      colOf W2.s253.t.tag (2+j) == colOf W1.s254.t.tag (2+j)) = true := Eq.refl true
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem same_fingerprint {c : Config} (t : IOP.BaseTrace c E) (e : Entry) :
    fingerprint paymentV2 t e = fingerprint pay t e := by
  have win (i : ℕ) (hi : i < (table.span e.window).2) : (table.span e.window).1+i < 24 := by
    by_cases hw : e.window < table.windows.length
    · have h := span_le (table_windows Frozen.table_ok.1) _ hw
      change _ ≤ 24 at h
      omega
    · have hn := List.getElem?_eq_none (Nat.le_of_not_lt hw) (l := table.windows)
      unfold Table.span at hi
      cases h : table.windows.length <;> simp only [h,span,hn,Nat.not_lt_zero] at hi
  simp only [fingerprint,show theTable paymentV2 = table by rfl,show theTable pay = table by rfl]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun k => Polynomial.X ^ (i+1) * Polynomial.C
    (if h : k < c.base then t ⟨k,h⟩ (rowOf (e.block * 2^table.nl + e.lo)) else 0))
    (payment_column _ (win i (Finset.mem_range.mp hi)))

private theorem layout_eq {c : Config} (a b : Description) (bit : ℕ → Bool)
    (t : IOP.BaseTrace c E) (ht : theTable a = theTable b)
    (hf : fingerprint a t = fingerprint b t) : layoutOf a bit t = layoutOf b bit t := by
  have ext (x y : IOP.Links c E) (he : x.enabled = y.enabled) (hs : x.src = y.src)
      (hd : x.dst = y.dst) : x = y := by
    cases x; cases y; dsimp only at *; cases he; cases hs; cases hd; rfl
  have ep (i : Fin c.links) : pairEntry a i = pairEntry b i := by
    simp only [pairEntry,producers,ht]
  have partnerEq (e : Entry) : partner a e = partner b e :=
    congrArg (fun (tb : Table) => (tb.entries.find? fun (f : Entry) => f.tagDelta = e.tagDelta ∧
      ¬ f.side < tb.nP).getD e) ht
  apply ext
  · have filter_eq (p q : Fin c.links → Prop) [DecidablePred p] [DecidablePred q]
        (eq : ∀ i, p i ↔ q i) : Finset.univ.filter p = Finset.univ.filter q := by
      ext i
      simp only [Finset.mem_filter,eq]
    dsimp only [layoutOf]
    apply filter_eq
    intro i
    simp only [pairOn,ep,partnerEq,hf]
  · simp only [layoutOf,ep,hf]
  · simp only [layoutOf,ep,partnerEq,hf]

theorem same_layout {c : Config} (bit : ℕ → Bool) (t : IOP.BaseTrace c E) :
    layoutOf paymentV2 bit t = layoutOf pay bit t := by
  exact layout_eq _ _ bit t rfl (funext (same_fingerprint t))

theorem same_helper (e : Env E) (j : ℕ) :
    helperTerm paymentV2 (beforeTail paymentV2 e).regs j =
    helperTerm pay (beforeTail pay e).regs j := by
  have h := (Fusion.before_same registered_v1 e).regs
  unfold helperTerm logupRec
  rw [(Cert.result W1.certified).2.2,(Cert.result W2.certified).2.2]
  let f := fun r : ℕ → E => if j = 0 then r 77 else if j = 1 then (1-r 439)*r 77
    else if j = 2 then r 78 else if j = 3 then (1-r 439)*r 78 else 0
  change f (beforeTail paymentV2 e).regs = f (beforeTail pay e).regs
  simp only [f,h 77 (by omega),h 78 (by omega),h 439 (by omega)]

theorem same_result (e : Env E) : result paymentV2 e = result pay e := by
  have h := Fusion.run_same registered_v1 e
  rw [result,result,← h.cs,← h.ss]
  rfl

variable (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry cfg I₂ B E K)
    (zk : ZkWeights cfg E K)

theorem same_air : airOf paymentV2 pub bit ξ D zk = airOf pay pub bit ξ D zk := by
  have cs (e : Env E) := (Fusion.run_same registered_v1 e).cs.symm
  simp only [airOf,same_result,cs,same_helper,same_layout]
  rfl

theorem to_v2_relation : relOf paymentV2 pub bit ξ D zk = relOf pay pub bit ξ D zk := by
  have w : width paymentV2 = width pay := by
    rw [width,width,tag_count registered_v2.1,tag_count registered_v1.1]
    rfl
  have abstractRel (d : Description) (c : Config) (hc : cfgOf d = c) :
      width d ≤ c.lanes := by
    subst c
    exact min_le_left _ _
  let mk := fun (a : IOP.Air cfg I₂ E K) (k : ℕ) (h : k ≤ (cfg).lanes) =>
    (⟨k, Fin.castLEEmb h, fun t r j => a.rows ((0,0),0,0)
      (fun col row => if hc : col.val < (cfg).base then D.b (t ⟨col.val,hc⟩ row) else 0)
      r (Fin.castLE h j), fun t => a.link (IOP.liftTrace cfg D t)⟩ : IOP.Relation cfg B E)
  change mk (airOf paymentV2 pub bit ξ D zk) _ (abstractRel paymentV2 cfg rfl) =
    mk (airOf pay pub bit ξ D zk) _ (abstractRel pay cfg rfl)
  rw [same_air]
  exact congrArg (fun k : Fin ((cfg).lanes+1) =>
    mk (airOf pay pub bit ξ D zk) k.val (Nat.le_of_lt_succ k.isLt))
    (Fin.ext (a := ⟨width paymentV2,Nat.lt_succ_of_le (abstractRel paymentV2 cfg rfl)⟩)
      (b := ⟨width pay,Nat.lt_succ_of_le (abstractRel pay cfg rfl)⟩) w)

#print axioms same_air
#print axioms to_v2_relation
end StarkGen.Bytecode.Payment
