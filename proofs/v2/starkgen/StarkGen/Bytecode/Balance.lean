import StarkGen.Bytecode.Pairs

open Finset Polynomial
open scoped Classical
noncomputable section
namespace StarkGen.Bytecode
variable {d : Description} {E : Type} [Field E]

def gate (bit : ℕ → Bool) (e : Entry) : E :=
  if e.cond = 0 then 1 else if e.cond = 1 then (if bit e.condPub then 1 else 0)
  else (if bit e.condPub then 0 else 1)

def number (tb : Table) (e : Entry) := e.block * 2^tb.nl + e.lo
def location (d : Description) (e : Entry) : IOP.Row (cfgOf d) := rowOf (number (theTable d) e)
def cell (d : Description) (r : IOP.Row (cfgOf d)) (k : ℕ) :=
  (theTable d).entries.toFinset.filter fun e => e.side = k ∧ location d e = r
def sideSet (tb : Table) (b : Bool) := if b then range tb.nP else Ico tb.nP (tb.nP + tb.nC)

variable (hv : validOk d = true) (p : PairData d)
include p

theorem number_lt {e : Entry} (he : e ∈ (theTable d).entries) :
    number (theTable d) e < 2^d.shape.n := by
  have h := table_entries p.valid e he
  have hs : (theTable d).nl ≤ d.shape.n := by
    have ht := p.valid
    simp only [tableOk,splitOk,Bool.and_eq_true,decide_eq_true_eq] at ht
    tauto
  simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 := h.1.1.1.1.1.2
  have h2 := h.1.1.1.1.2
  have h3 := Nat.mul_le_mul_right (2^(theTable d).nl) (show e.block+1 ≤ 2^(d.shape.n-(theTable d).nl) from h1)
  rw [Nat.add_mul,one_mul,← pow_add,Nat.sub_add_cancel hs] at h3
  unfold number
  omega

include hv in
theorem cell_unique {r k} {e f : Entry} (he : e ∈ cell d r k) (hf : f ∈ cell d r k) : e = f := by
  simp only [cell,mem_filter,List.mem_toFinset] at he hf
  have hh := congrArg rowIdx (he.2.2.trans hf.2.2.symm)
  rw [location,location,index_inverse (dim hv) (number_lt p he.1),
    index_inverse (dim hv) (number_lt p hf.1)] at hh
  have aux (x : Entry) (hx : x ∈ (theTable d).entries) :
      number (theTable d) x / 2^(theTable d).nl = x.block ∧
      number (theTable d) x % 2^(theTable d).nl = x.lo := by
    have hx' := table_entries p.valid x hx
    simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at hx'
    have hl := hx'.1.1.1.1.2
    unfold number
    constructor
    · rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hl,Nat.zero_add]
    · simp [Nat.mod_eq_of_lt hl]
  have hd := aux e he.1
  rw [hh] at hd
  have hd' := aux f hf.1
  have eq : entryKey e = entryKey f := by
    simp only [entryKey,Prod.mk.injEq]; exact ⟨he.2.1.trans hf.2.1.symm,hd.2.symm.trans hd'.2,hd.1.symm.trans hd'.1⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he.1
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hf.1
  obtain rfl := key_injective p.valid hi hj eq
  rfl

theorem side_partition (b : Bool) (f : Entry → E) :
    (∑ r, ∑ k ∈ sideSet (theTable d) b, ∑ e ∈ cell d r k, f e) =
      ∑ e ∈ entries (theTable d) b, f e := by
  rw [sum_comm]
  have aux (k : ℕ) : (∑ r, ∑ e ∈ cell d r k, f e) =
      ∑ e ∈ (theTable d).entries.toFinset.filter (fun e => e.side = k), f e := by
    rw [← sum_fiberwise_of_maps_to (g := location d) (t := univ) (fun _ _ => mem_univ _)]
    simp only [cell,filter_filter]
  simp only [aux]
  rw [← sum_fiberwise_of_maps_to (s := entries (theTable d) b) (g := Entry.side)
    (t := sideSet (theTable d) b) (f := f) (by
      intro e he
      have h := table_entries p.valid e (List.mem_toFinset.mp (mem_filter.mp he).1)
      simp only [entryOk,Bool.and_eq_true,decide_eq_true_eq] at h
      cases b <;> simp [sideSet,entries,Side] at he ⊢ <;> omega)]
  refine sum_congr rfl fun k hk => ?_
  apply sum_congr _ (fun i _ => rfl)
  ext e
  cases b <;> simp [sideSet,entries,Side] at hk ⊢ <;> grind

variable (bit : ℕ → Bool) (t : IOP.BaseTrace (cfgOf d) E) (z : E × E)

def contribution (d : Description) (bit : ℕ → Bool) (t : IOP.BaseTrace (cfgOf d) E) (z : E × E)
    (e : Entry) : E := gate bit e * (z.2 - (fingerprint d t e).eval z.1)⁻¹

theorem endpoints_safe (h : ((layoutOf d bit t).guard z.1).eval z.2 ≠ 0)
    {e : Entry} (he : e ∈ (theTable d).entries) : z.2 - (fingerprint d t e).eval z.1 ≠ 0 := by
  let b := decide (e.side < (theTable d).nP)
  obtain ⟨i,hi⟩ := endpoint_onto p (b := b) (e := e) (mem_filter.mpr ⟨List.mem_toFinset.mpr he,rfl⟩)
  have h' := (Fractions.safe _ z h).2 i
  rw [← hi]
  generalize b = b'
  cases b'
  · exact h'.2
  · exact h'.1

theorem sum_endpoints [Fintype E] (hE : Nat.card E = (2 ^ 31 - 1)^5) (b : Bool) :
    (∑ e ∈ entries (theTable d) b, contribution d bit t z e) =
      Fractions.reciprocal (layoutOf d bit t) z
        (if b then (layoutOf d bit t).src else (layoutOf d bit t).dst) := by
  have eq : (∑ e ∈ entries (theTable d) b, contribution d bit t z e) =
      ∑ i, contribution d bit t z (endEntry d b i) := by
    symm
    refine sum_bij (fun i _ => endEntry d b i) (fun i _ => endpoint_mem p b i) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ he
      exact tag_inj p (by rw [← endpoint_tag b i,← endpoint_tag b j,he])
    · intro e he
      obtain ⟨i,hi⟩ := endpoint_onto p he
      exact ⟨i,mem_univ _,hi⟩
  rw [eq,Fractions.reciprocal,← sum_filter_of_ne (p := fun i => i ∈ (layoutOf d bit t).enabled)]
  · simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun i hi => ?_
    have h := (enabled_iff p hE bit t i).mp hi
    obtain ⟨hc,hp⟩ := endpoint_cond p b i
    have hg : gate (E := E) bit (endEntry d b i) = 1 := by
      simp only [gate,hc,hp]
      unfold pairOn at h
      split_ifs <;> grind
    rw [contribution,hg,one_mul]
    cases b <;> rfl
  · intro i _ hn
    rw [enabled_iff p hE]
    obtain ⟨hc,hp⟩ := endpoint_cond p b i
    have h := producer_info p i
    simp only [entryOk,Bool.and_eq_true] at h
    have hle : (pairEntry d i).cond ≤ 2 := by
      split at h
      · omega
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at h; exact h.2.1
    simp only [contribution,gate,hc,hp] at hn
    unfold pairOn
    split_ifs at hn <;> simp_all only [zero_mul,ne_eq,not_true_eq_false] <;> grind

#print axioms sum_endpoints
#print axioms cell_unique
end StarkGen.Bytecode
