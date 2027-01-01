import StarkGen.Bytecode.AirOf

/-!
# Non-interference of clean lanes, and `RowLayout` for `airOf`

The S8 walk (`scope'Walk`, `Checks.lean`) marks a register clean when its
value is computed from base-column claims, public inputs, constants and the
sumcheck point only. `run_agree` proves, by induction over the program, that
two runs whose inputs agree on those data agree on every clean register and
on every lane that the walk records as clean. Under S8 the lanes before the
two `LOGUP` outputs are clean, which gives `RowLayout` for `airOf d` and the
relation `relOf d` with the identity row permutation.
-/

open Finset
open scoped Classical

namespace StarkGen.Bytecode

open StarkGen

theorem mem_blockList {r t m : ℕ} : r ∈ blockList t m ↔ t ≤ r ∧ r < t + m := by
  simp only [blockList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨r - t, by omega, by omega⟩

/-! ## What `validate` guarantees about single instructions -/

theorem foldl_walk_ok {d : Description} :
    ∀ (l : List Instr) (w : Walk), (l.foldl (walkStep d) w).ok = true → w.ok = true
  | [], _, h => h
  | ins :: l, w, h => by
    rw [List.foldl_cons] at h
    have := foldl_walk_ok l _ h
    simp only [walkStep, Bool.and_eq_true] at this
    exact this.1

theorem foldl_walk_operand {d : Description} :
    ∀ (l : List Instr) (w : Walk), (l.foldl (walkStep d) w).ok = true →
      ∀ ins ∈ l, operandOk d ins = true
  | [], _, _ => by simp
  | ins :: l, w, h => by
    rw [List.foldl_cons] at h
    have h1 := foldl_walk_ok l _ h
    simp only [walkStep, walkGood, Bool.and_eq_true] at h1
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1.2.2
    · exact foldl_walk_operand l _ h i hi

theorem valid_operand {d : Description} (h : validOk d = true) : ∀ ins ∈ d.code, operandOk d ins = true := by
  have hw : (walk d).ok = true := by
    simp only [validOk, Bool.and_eq_true] at h
    tauto
  exact foldl_walk_operand d.code _ hw

theorem valid_rowSets {d : Description} (h : validOk d = true) :
    ∀ g ∈ d.rowSets, rowSetOk d.shape.n g = true := by
  simp only [validOk, Bool.and_eq_true, List.all_eq_true] at h
  tauto

/-! ## The invariant -/

theorem valid_tables {d : Description} (h : validOk d = true) :
    ∀ tb ∈ d.tables, tableOk d tb = true := by
  simp only [validOk, Bool.and_eq_true, List.all_eq_true] at h
  tauto

/-! ## Windows -/

theorem span_fuel (ws : List Window)
    (hw : ∀ (w a b : ℕ), ws[w]? = some (Window.concat a b) → a < w ∧ b < w) :
    ∀ w f, w < f → span ws f w = span ws (w + 1) w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [span]
    cases hx : ws[w]? with
    | none => rfl
    | some x =>
      cases x with
      | direct st len => rfl
      | concat a b =>
        obtain ⟨ha, hb⟩ := hw w a b hx
        simp only
        rw [ih a ha f (by omega), ih a ha w (by omega), ih b hb f (by omega), ih b hb w (by omega)]

theorem windows_concat {tb : Table} (h : windowsOk tb = true) :
    ∀ (w a b : ℕ), tb.windows[w]? = some (Window.concat a b) → a < w ∧ b < w := by
  intro w a b hx
  have hw : w < tb.windows.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
  simp only [windowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have := (h w hw).1
  rw [hx] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2⟩

theorem table_span_succ {tb : Table} (h : windowsOk tb = true) {w : ℕ} (hw : w < tb.windows.length) :
    tb.span w = span tb.windows (w + 1) w :=
  span_fuel _ (windows_concat h) w _ hw

/-- Every window lies inside the window block. -/
theorem span_le {tb : Table} (h : windowsOk tb = true) :
    ∀ w < tb.windows.length, (tb.span w).1 + (tb.span w).2 ≤ tb.nLanes := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw
    have hx := h
    simp only [windowsOk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hx
    have hcase := (hx w hw).1
    rw [table_span_succ h hw]
    simp only [span]
    cases hwx : tb.windows[w]? with
    | none => rw [hwx] at hcase; cases hcase
    | some x =>
      rw [hwx] at hcase
      cases x with
      | direct st len =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
        simp only; omega
      | concat a b =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcase
        obtain ⟨⟨ha, hb⟩, hab⟩ := hcase
        simp only
        rw [span_fuel _ (windows_concat h) a w (by omega), span_fuel _ (windows_concat h) b w (by omega),
          ← table_span_succ h (by omega : a < tb.windows.length),
          ← table_span_succ h (by omega : b < tb.windows.length)]
        have := ih b hb (by omega)
        omega

/-! ## `LOGUP` congruence -/

theorem table_windows {d : Description} {tb : Table} (ht : tableOk d tb = true) : windowsOk tb = true := by
  simp only [tableOk, Bool.and_eq_true] at ht
  tauto

theorem table_entries {d : Description} {tb : Table} (ht : tableOk d tb = true) :
    ∀ e ∈ tb.entries, entryOk d tb e = true := by
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true] at ht
  tauto

theorem sideV_congr {F : Type} [CommRing F] (tb : Table) {f₁ f₂ : Entry → F}
    (h : ∀ e ∈ tb.entries, f₁ e = f₂ e) : sideV tb f₁ = sideV tb f₂ := by
  funext σ
  exact congrArg List.sum (List.map_congr_left fun e he => h e (List.mem_of_mem_filter he))

theorem windowValue_congr {F : Type} [CommRing F] {tb : Table} (h : windowsOk tb = true)
    {zv₁ zv₂ : ℕ → F} (hz : ∀ i < tb.nLanes, zv₁ i = zv₂ i) {w : ℕ} (hw : w < tb.windows.length)
    (lam : F) : windowValue tb zv₁ w lam = windowValue tb zv₂ w lam := by
  have := span_le h w hw
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hz _ (by have := Finset.mem_range.mp hi; omega)]

theorem logupOut_congr {F : Type} [CommRing F] {d : Description} {tb : Table} (ht : tableOk d tb = true)
    (env : Env F) {zv₁ zv₂ hiv₁ hiv₂ lov₁ lov₂ : ℕ → F}
    (hz : ∀ i < tb.nLanes, zv₁ i = zv₂ i) (hh : ∀ i < 2 ^ (d.shape.n - tb.nl), hiv₁ i = hiv₂ i)
    (hl : ∀ i < 2 ^ tb.nl, lov₁ i = lov₂ i) (act lam chi h : F) :
    logupOut tb env zv₁ hiv₁ lov₁ act lam chi h = logupOut tb env zv₂ hiv₂ lov₂ act lam chi h := by
  have hw := table_windows ht
  have he := table_entries ht
  have key : ∀ e ∈ tb.entries, hiv₁ e.block = hiv₂ e.block ∧ lov₁ e.lo = lov₂ e.lo ∧
      e.window < tb.windows.length := by
    intro e hme
    have := he e hme
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨hh _ this.1.1.1.1.1.2, hl _ this.1.1.1.1.2, this.1.2⟩
  unfold logupOut
  rw [sideV_congr tb (f₁ := entryVal tb zv₁ hiv₁ lov₁ lam) (f₂ := entryVal tb zv₂ hiv₂ lov₂ lam)
      (fun e hme => by
        obtain ⟨a, b, c⟩ := key e hme
        simp only [entryVal, a, b, windowValue_congr hw hz c lam]),
    sideV_congr tb (f₁ := fun e => hiv₁ e.block * lov₁ e.lo * condVal env e)
      (f₂ := fun e => hiv₂ e.block * lov₂ e.lo * condVal env e)
      (fun e hme => by obtain ⟨a, b, _⟩ := key e hme; simp only [a, b])]

/-! ## The invariant -/

section NI
variable {F : Type} [CommRing F] (d : Description)

/-- Two interpreter inputs that agree on public inputs, bits, `ξ`, the
sumcheck point, the claims of base columns and of the columns in `P`, and the
challenge rows in `Q`. -/
structure EnvAgree (P Q : ℕ → Prop) (e₁ e₂ : Env F) : Prop where
  xi : e₁.xi = e₂.xi
  pub : e₁.pub = e₂.pub
  bit : e₁.bit = e₂.bit
  alpha : e₁.alpha = e₂.alpha
  claims : ∀ o c, (c < d.shape.nBase ∨ P c) → e₁.claims o c = e₂.claims o c
  ch : ∀ i, Q i → e₁.ch i = e₂.ch i

/-- The tags whose registers agree under `EnvAgree P Q`, `L` standing for
"the `LOGUP` outputs agree". -/
def Tag.ok (P Q : ℕ → Prop) (L : Prop) : Tag → Prop
  | .clean => True
  | .selprod .. => True
  | .selsum _ => True
  | .col c _ => c < d.shape.nBase ∨ P c
  | .ch i => Q i
  | .logup _ => L
  | .dirty => False

variable {d} in
theorem Tag.ok_of_isClean {P Q : ℕ → Prop} {L : Prop} {t : Tag} (h : t.isClean d = true) :
    t.ok d P Q L := by
  cases t <;> simp_all [Tag.isClean, Tag.ok]

/-- When the S8 walk gives a written register `r` a tag in `Tag.ok P Q L`. -/
def cleanOut (P Q : ℕ → Prop) (L : Prop) (s : ScopeWalk') : Instr → ℕ → Prop
  | .ldcol _ c _, _ => c < d.shape.nBase ∨ P c
  | .ldcols t c _ _, r => c + (r - t) < d.shape.nBase ∨ P (c + (r - t))
  | .ldch _ i, _ => Q i
  | .ldchs t i _, r => Q (i + (r - t))
  | .selprod .., _ => True
  | .logup _ tb z hi lo act reps, _ => L ∧ logupGood d s.tag tb z hi lo act reps = true
  | .emit _, _ => False
  | .emitsum _, _ => False
  | ins, _ => ∀ x ∈ reads d ins, (s.tag x).isClean d = true

theorem tag_step (P Q : ℕ → Prop) (L : Prop) (s : ScopeWalk') (ins : Instr) (r : ℕ)
    (h : ((scope'Step d s ins).tag r).ok d P Q L) :
    (r ∉ writes ins ∧ (s.tag r).ok d P Q L) ∨ (r ∈ writes ins ∧ cleanOut d P Q L s ins r) := by
  cases ins <;>
    simp only [scope'Step, setTagB, setTagC, writes, cleanOut, mem_blockList, List.mem_singleton,
      tagsClean, List.all_eq_true] at h ⊢ <;>
    (try split_ifs at h) <;> simp_all [Tag.ok]

/-- `POS2` has a Poseidon2 section (rule 2 via `operandOk`). -/
def posOk : Instr → Prop
  | .pos2 .. => d.poseidon.isSome = true
  | .logup _ t .. => t < d.tables.length
  | _ => True

theorem step_frame (e : Env F) (s : State F) (ins : Instr) (r : ℕ) (hr : r ∉ writes ins) :
    (step d e s ins).regs r = s.regs r := by
  cases ins <;>
    simp only [step, writes, State.set, State.setBlock, mem_blockList, List.mem_singleton] at hr ⊢ <;>
    (try split) <;> simp_all

/-- The operand tags that S10 fixes are in `Tag.ok P Q L` once every column and
the challenge rows `0..3` agree. -/
theorem logupGood_ok {P Q : ℕ → Prop} {L : Prop} (hL : (∀ c, P c) ∧ ∀ i < 4, Q i) {t : ℕ → Tag}
    {tb z hi lo act : ℕ} {reps : List Rep} (h : logupGood d t tb z hi lo act reps = true) :
    (∀ i < 2 ^ (d.shape.n - (d.table tb).nl), (t (hi + i)).ok d P Q L) ∧
    (∀ i < 2 ^ (d.table tb).nl, (t (lo + i)).ok d P Q L) ∧ (t act).ok d P Q L ∧
    (∀ i < (d.table tb).nLanes, (t (z + i)).ok d P Q L) ∧ reps.length = 2 ∧
    ∀ j < 2, (t (reps.getD j default).lam).ok d P Q L ∧ (t (reps.getD j default).chi).ok d P Q L ∧
      (t (reps.getD j default).h).ok d P Q L := by
  simp only [logupGood, blocksOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hhi, hlo⟩, hact⟩, hz⟩, hlen, hreps⟩ := h
  refine ⟨fun i hi => by rw [hhi i hi]; trivial, fun i hi => by rw [hlo i hi]; trivial, ?_,
    fun i hi => ?_, hlen, fun j hj => ?_⟩
  · revert hact; cases t act <;> simp [Tag.ok]
  · have := hz (z + i) (mem_blockList.mpr ⟨by omega, by omega⟩)
    revert this; cases t (z + i) <;> simp [Tag.ok, hL.1]
  · obtain ⟨⟨hl, hc⟩, hh⟩ := hreps j hj
    refine ⟨by rw [hl]; exact hL.2 _ (by omega), by rw [hc]; exact hL.2 _ (by omega), ?_⟩
    revert hh; cases t (reps.getD j default).h <;> simp [Tag.ok, hL.1]

theorem step_agree (P Q : ℕ → Prop) (L : Prop) (hL : L → (∀ c, P c) ∧ ∀ i < 4, Q i)
    (tw : ScopeWalk') (e₁ e₂ : Env F) (he : EnvAgree d P Q e₁ e₂) (s₁ s₂ : State F)
    (hs' : ∀ x, (tw.tag x).ok d P Q L → s₁.regs x = s₂.regs x)
    (ins : Instr) (hP : posOk d ins) (hrs : ∀ g ∈ d.rowSets, rowSetOk d.shape.n g = true)
    (htb : ∀ tb ∈ d.tables, tableOk d tb = true)
    (r : ℕ) (hr : r ∈ writes ins) (hc : cleanOut d P Q L tw ins r) :
    (step d e₁ s₁ ins).regs r = (step d e₂ s₂ ins).regs r := by
  have hs : ∀ x, (tw.tag x).isClean d = true → s₁.regs x = s₂.regs x :=
    fun x hx => hs' x (Tag.ok_of_isClean hx)
  obtain ⟨xi, pub, bit, cl₁, al, ch₁⟩ := e₁
  obtain ⟨xi', pub', bit', cl₂, al', ch₂⟩ := e₂
  obtain ⟨hxi, hpub, hbit, hal, hcl, hch⟩ := he
  simp only at hxi hpub hbit hal hcl hch
  subst hxi hpub hbit hal
  cases ins with
  | ldcol t c o =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    simp [step, State.set, hcl o c hc]
  | ldcols t c m o =>
    simp only [writes, mem_blockList] at hr
    simp only [cleanOut] at hc
    simp only [step, State.setBlock, if_pos hr]
    exact hcl o _ hc
  | ldch t i =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    simp [step, State.set, hch i hc]
  | ldchs t i m =>
    simp only [writes, mem_blockList] at hr
    simp only [cleanOut] at hc
    simp only [step, State.setBlock, if_pos hr]
    exact hch _ hc
  | logup t tbl z hi lo act reps =>
    simp only [writes, mem_blockList] at hr
    simp only [cleanOut] at hc
    obtain ⟨hLL, hgood⟩ := hc
    obtain ⟨hhi, hlo, hact, hz, hlen, hreps⟩ := logupGood_ok d (hL hLL) hgood
    simp only [step, State.setBlock, if_pos hr]
    have hj : r - t < 2 := by omega
    obtain ⟨hla, hchi, hh⟩ := hreps _ hj
    have htab : tableOk d (d.tables.getD tbl default) = true := by
      simp only [posOk] at hP
      exact htb _ (by rw [List.getD_eq_getElem _ _ hP]; exact List.getElem_mem hP)
    have hsame : ∀ (cl : ℕ → ℕ → F) (chf : ℕ → F), condVal ⟨xi, pub, bit, cl, al, chf⟩ =
        condVal (⟨xi, pub, bit, cl₂, al, ch₂⟩ : Env F) := fun _ _ => rfl
    rw [logupOut_congr htab _ (zv₂ := fun i => s₂.regs (z + i)) (hiv₂ := fun i => s₂.regs (hi + i))
      (lov₂ := fun i => s₂.regs (lo + i)) (fun i hi' => hs' _ (hz i hi')) (fun i hi' => hs' _ (hhi i hi'))
      (fun i hi' => hs' _ (hlo i hi')), hs' _ hact, hs' _ hla, hs' _ hchi, hs' _ hh]
    rfl
  | emit => simp [writes] at hr
  | emitsum => simp [writes] at hr
  | selprod t first len =>
    simp only [writes, mem_blockList] at hr
    simp only [step, State.setBlock, if_pos hr]
  | selsum t set hi lo =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    have H : ∀ x ∈ reads d (.selsum r set hi lo), s₁.regs x = s₂.regs x := fun x hx => hs x (hc x hx)
    simp only [reads, List.mem_append, mem_blockList, Description.setNl] at H
    simp only [step, State.set, Function.update_self]
    by_cases hset : set < d.rowSets.length
    · have hg := hrs (d.rowSets.getD set default)
        (by rw [List.getD_eq_getElem _ _ hset]; exact List.getElem_mem hset)
      simp only [rowSetOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hgs⟩, _⟩, _⟩ := hg
      refine congrArg List.sum (List.map_congr_left fun g hgm => ?_)
      obtain ⟨⟨⟨⟨⟨_, _⟩, hlo⟩, _⟩, _⟩, hhi⟩ := hgs g hgm
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun h hh => H _ (Or.inl ?_))
        have := hhi h hh; omega
      · refine congrArg List.sum (List.map_congr_left fun l hl => H _ (Or.inr ?_))
        have := hlo l hl; omega
    · rw [List.getD_eq_default _ _ (by omega)]
      rfl
  | dots t k flag ts =>
    simp only [writes, mem_blockList] at hr
    simp only [cleanOut] at hc
    have H : ∀ x ∈ reads d (.dots t k flag ts), s₁.regs x = s₂.regs x := fun x hx => hs x (hc x hx)
    simp only [reads, List.mem_map] at H
    simp only [step, State.setBlock, if_pos hr]
    split_ifs
    · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      rw [H q.src ⟨q, (List.mem_filter.mp hq).1, rfl⟩]
      rfl
    · refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      exact H q.src ⟨q, (List.mem_filter.mp hq).1, rfl⟩
  | pos2 t z s' x u blk loc rate =>
    simp only [writes, mem_blockList] at hr
    simp only [cleanOut] at hc
    simp only [posOk, Option.isSome_iff_exists] at hP
    obtain ⟨P, hP⟩ := hP
    have H : ∀ y ∈ reads d (.pos2 t z s' x u blk loc rate), s₁.regs y = s₂.regs y :=
      fun y hy => hs y (hc y hy)
    simp only [reads, List.mem_append, mem_blockList, List.mem_singleton] at H
    simp only [step, hP, State.setBlock, if_pos hr]
    have hz : (fun i : Fin 24 => s₁.regs (z + ↑i)) = fun i : Fin 24 => s₂.regs (z + ↑i) :=
      funext fun i => H _ (by have := i.isLt; omega)
    have hs' : (fun i : Fin 24 => s₁.regs (s' + ↑i)) = fun i : Fin 24 => s₂.regs (s' + ↑i) :=
      funext fun i => H _ (by have := i.isLt; omega)
    have hx : (fun i : Fin 24 => s₁.regs (x + ↑i)) = fun i : Fin 24 => s₂.regs (x + ↑i) :=
      funext fun i => H _ (by have := i.isLt; omega)
    have hu : (fun i : Fin 3 => s₁.regs (u + ↑i)) = fun i : Fin 3 => s₂.regs (u + ↑i) :=
      funext fun i => H _ (by have := i.isLt; omega)
    have hl : (fun i : Fin 16 => s₁.regs (loc + ↑i)) = fun i : Fin 16 => s₂.regs (loc + ↑i) :=
      funext fun i => H _ (by have := i.isLt; omega)
    have hb : s₁.regs blk = s₂.regs blk := H _ (by omega)
    rw [hz, hs', hx, hu, hl, hb]
  | sum t rs =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut, reads] at hc
    simp only [step, State.set, Function.update_self]
    exact congrArg List.sum (List.map_congr_left fun x hx => hs x (hc x hx))
  | lanes t ts =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    simp only [step, State.set, Function.update_self]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, sr, g⟩ hq => ?_)
    have ha := hs a (hc _ (List.mem_map.mpr ⟨(a, sr, g), hq, rfl⟩))
    simp only [ha]
    cases sr <;> cases g <;> rfl
  | linc t ts =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    simp only [step, State.set, Function.update_self]
    refine congrArg List.sum (List.map_congr_left fun ⟨a, sr⟩ hq => ?_)
    have : s₁.regs a = s₂.regs a := hs _ (hc _ (List.mem_map.mpr ⟨(a, sr), hq, rfl⟩))
    simp only [this]
    cases sr <;> rfl
  | _ =>
    simp only [writes, List.mem_singleton] at hr; subst hr
    simp only [cleanOut] at hc
    have H := fun x hx => hs x (hc x hx)
    simp only [reads, List.mem_cons, List.not_mem_nil] at H
    simp [step, State.set, Function.update_self] <;> (try simp_all)

/-- The invariant of `run_agree`. -/
structure Inv (P Q : ℕ → Prop) (L : Prop) (tw : ScopeWalk') (s₁ s₂ : State F) : Prop where
  regs : ∀ r, (tw.tag r).ok d P Q L → s₁.regs r = s₂.regs r
  len₁ : s₁.cs.length = tw.lanes.length
  len₂ : s₂.cs.length = tw.lanes.length
  cs : ∀ (j : ℕ) (g : Tag), tw.lanes[j]? = some g → g.ok d P Q L → s₁.cs[j]? = s₂.cs[j]?

theorem lanes_step (s : ScopeWalk') (ins : Instr) :
    (scope'Step d s ins).lanes = match ins with
      | .emit a => s.lanes ++ [s.tag a]
      | _ => s.lanes := by
  cases ins <;> rfl

theorem cs_step (e : Env F) (s : State F) (ins : Instr) :
    (step d e s ins).cs = match ins with
      | .emit a => s.cs ++ [s.regs a]
      | _ => s.cs := by
  cases ins <;> simp only [step, State.set, State.setBlock] <;> (try split) <;> rfl

theorem inv_step (P Q : ℕ → Prop) (L : Prop) (hL : L → (∀ c, P c) ∧ ∀ i < 4, Q i)
    (tw : ScopeWalk') (e₁ e₂ : Env F) (he : EnvAgree d P Q e₁ e₂) (s₁ s₂ : State F)
    (hi : Inv d P Q L tw s₁ s₂) (ins : Instr) (hP : posOk d ins)
    (hrs : ∀ g ∈ d.rowSets, rowSetOk d.shape.n g = true)
    (htb : ∀ tb ∈ d.tables, tableOk d tb = true) :
    Inv d P Q L (scope'Step d tw ins) (step d e₁ s₁ ins) (step d e₂ s₂ ins) := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
  · rcases tag_step d P Q L tw ins r hr with ⟨hw, hc⟩ | ⟨hw, hc⟩
    · rw [step_frame d e₁ s₁ ins r hw, step_frame d e₂ s₂ ins r hw]
      exact hi.regs r hc
    · exact step_agree d P Q L hL tw e₁ e₂ he s₁ s₂ hi.regs ins hP hrs htb r hw hc
  · rw [lanes_step, cs_step]; cases ins <;> simp [hi.len₁]
  · rw [lanes_step, cs_step]; cases ins <;> simp [hi.len₂]
  · intro j g hj hc
    rw [cs_step, cs_step]
    rw [lanes_step] at hj
    cases ins with
    | emit a =>
      simp only at hj ⊢
      by_cases hjl : j < tw.lanes.length
      · rw [List.getElem?_append_left hjl] at hj
        rw [List.getElem?_append_left (by rw [hi.len₁]; exact hjl),
          List.getElem?_append_left (by rw [hi.len₂]; exact hjl)]
        exact hi.cs j g hj hc
      · rw [List.getElem?_append_right (by omega)] at hj
        rw [List.getElem?_append_right (by rw [hi.len₁]; omega),
          List.getElem?_append_right (by rw [hi.len₂]; omega), hi.len₁, hi.len₂]
        cases h : j - tw.lanes.length with
        | zero =>
          simp only [h, List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
          subst hj
          rw [hi.regs a hc]
        | succ k => simp [h] at hj
    | _ => exact hi.cs j g hj hc

theorem inv_init (P Q : ℕ → Prop) (L : Prop) :
    Inv d P Q L ScopeWalk'.init (State.init : State F) State.init :=
  ⟨fun _ _ => rfl, rfl, rfl, fun j g h => by simp [ScopeWalk'.init] at h⟩

/-- Non-interference: two runs on agreeing inputs agree on the registers and
lanes whose S8 tags are in `Tag.ok P Q L`. -/
theorem run_agree (P Q : ℕ → Prop) (L : Prop) (hL : L → (∀ c, P c) ∧ ∀ i < 4, Q i)
    (e₁ e₂ : Env F) (he : EnvAgree d P Q e₁ e₂) (hv : validOk d = true) :
    Inv d P Q L (scope'Walk d) (run d e₁) (run d e₂) := by
  have hP : ∀ ins ∈ d.code, posOk d ins := by
    intro ins hins
    have := valid_operand hv ins hins
    cases ins <;> simp_all [posOk, operandOk]
  have hrs := valid_rowSets hv
  have htb := valid_tables hv
  unfold scope'Walk run
  suffices ∀ (l : List Instr), (∀ ins ∈ l, posOk d ins) → ∀ tw (s₁ s₂ : State F),
      Inv d P Q L tw s₁ s₂ →
      Inv d P Q L (l.foldl (scope'Step d) tw) (l.foldl (step d e₁) s₁) (l.foldl (step d e₂) s₂) from
    this d.code hP _ _ _ (inv_init d P Q L)
  intro l
  induction l with
  | nil => intro _ _ _ _ h; exact h
  | cons ins l ih =>
    intro hl tw s₁ s₂ h
    simp only [List.foldl_cons]
    exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ _ _
      (inv_step d P Q L hL tw e₁ e₂ he s₁ s₂ h ins (hl ins List.mem_cons_self) hrs htb)

end NI

end StarkGen.Bytecode

/-! ## `RowLayout` for `airOf d` -/

namespace StarkGen.Bytecode

open StarkGen

variable {B E K I₂ : Type} [Field B] [Field E] [Field K]

theorem s8_clean {d : Description} (h8 : s8 d = true) (j : ℕ) (hj : j < width d) :
    ∃ g, (scope'Walk d).lanes[j]? = some g ∧ g.isClean d = true := by
  unfold s8 at h8
  unfold width at hj
  have hk : j < (scope'Walk d).lanes.length := by split at hj <;> omega
  refine ⟨(scope'Walk d).lanes[j], List.getElem?_eq_getElem hk, ?_⟩
  split at h8
  · exact List.all_eq_true.mp h8 _ (List.getElem_mem hk)
  · rename_i ht
    rw [if_neg ht] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
    have hmem : (scope'Walk d).lanes[j] ∈ (scope'Walk d).lanes.take ((scope'Walk d).lanes.length - 2) := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp⟩
    exact List.all_eq_true.mp h8.1.2 _ hmem

/-- `RowLayout` for the denotation of a description that passes `validate`
and S8, with the identity row permutation and the relation `relOf d`. -/
theorem rowLayout (d : Description) (hv : validOk d = true) (h8 : s8 d = true)
    (pub : ℕ → E) (bit : ℕ → Bool) (ξ : E) (D : IOP.Geometry (cfgOf d) I₂ B E K)
    (zk : ZkWeights (cfgOf d) E K) :
    IOP.RowLayout (cfgOf d) D (airOf d pub bit ξ D zk) (Equiv.refl _) (relOf d pub bit ξ D zk) := by
  refine ⟨fun z t a hbase i j => ?_, fun a => rfl⟩
  obtain ⟨g, hg, hc⟩ := s8_clean h8 j.val j.isLt
  simp only [relOf, airOf, IOP.unpermute, Equiv.refl_apply]
  split
  · rfl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  congr 1
  refine ((run_agree d (fun _ => False) (fun _ => False) False (fun h => h.elim) _ _ ?_ hv).cs
    j.val g hg (Tag.ok_of_isClean hc))
  refine ⟨rfl, rfl, rfl, rfl, fun o c hcb' => ?_, fun _ h => h.elim⟩
  have hcb : c < d.shape.nBase := hcb'.resolve_right id
  have hcol : c < (cfgOf d).cols := by
    show c < d.shape.nCols
    unfold Shape.nCols; omega
  have hb : c < (cfgOf d).base := hcb
  by_cases ho : o < d.shape.nOpen
  · simp only [termEnv, claimsOf, claimAt, if_pos ho, dif_pos hcol, dif_pos hb]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have := hbase ⟨c, hb⟩ r
    rw [IOP.baseOf_eq (cfgOf d) t ⟨c, hb⟩ hcol] at this
    exact this.symm
  · simp only [termEnv, claimsOf, if_neg ho]

end StarkGen.Bytecode
