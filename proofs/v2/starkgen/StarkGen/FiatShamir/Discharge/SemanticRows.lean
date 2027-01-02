import StarkGen.FiatShamir.Discharge.Semantic
import StarkGen.FiatShamir.Discharge.ClaimReads
import StarkGen.FiatShamir.Discharge.RowLoop

/-! Recover the inputs to the semantic check from the successful loop,
including the payloads absorbed in the challenge and sumcheck rows. -/
open V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange.Strict.Sequential (readF)
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

variable {d : Description} {l : Layout}

theorem layout_rows (reg : Registered d) (h : layout d = some l) :
    l.cols = d.shape.nCols ∧ l.firstRound = d.shape.n+7 ∧
    l.claimsRow = d.shape.n+7+d.shape.n ∧
    l.claimsPayload = 20*(d.shape.nOpen+1)*d.shape.nCols := by
  unfold layout at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,e⟩ := h
  cases Option.some.inj e
  exact ⟨rfl,(challenge_count reg).1,congrArg (· + d.shape.n) (challenge_count reg).1,rfl⟩

private theorem guard_true {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  by_contra hn
  simp [guard,hn] at h

theorem parsed_body {r : ℕ} {p b : Bytes} (h : parseRecord d r p = some b) :
    p.drop 5 = b := by
  unfold parseRecord at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨_,_⟩,_,_,_,e⟩ := h
  exact Option.some.inj e

theorem digest_drop (p : Bytes) (n k : ℕ) : digest (p.drop n) k = digest p (n+k) := by
  unfold digest
  apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
  funext i
  simp [List.getElem?_drop, Nat.add_assoc]

theorem digest_take_prefix (p : Bytes) {n k : ℕ} (le : k+32 ≤ n) :
    digest (p.take n) k = digest p k := by
  unfold digest
  apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
  funext i
  simp only [List.getElem?_take_of_lt (show k+i.val < n by omega)]

theorem semantic_row {r pos stop : ℕ} {sem : Bytes} {hash : Hash}
    {s next : Digest} {u t v : F}
    (h : readRow l d r sem pos hash s u = some (stop,next,t,v)) :
    ∃ record payload a b, parseRecord d r record = some payload ∧
      hash (semanticInput s r record) = some a ∧ hash (octets a ++ [1]) = some b ∧
      hash (octets a ++ [2]) = some next ∧ ordinarySampleF b = t ∧
      (∀ t n, semShape d r = some (t,n) → stop = pos+5+n ∧ stop ≤ sem.length ∧
        record = slice sem pos (5+n)) ∧
      (r+1 = l.firstRound → readF payload 0 = v) ∧
      (l.firstRound ≤ r → roundEval payload d.protocol.sumcheckDegree u t = some v) := by
  unfold readRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨tag,size⟩,shape,_,bound,p,hp,a,ha,b,hb,z,hz,h⟩ := h
  have info (t n) (e : semShape d r = some (t,n)) :
      pos+5+size = pos+5+n ∧ pos+5+size ≤ sem.length ∧
      slice sem pos (5+size) = slice sem pos (5+n) := by
    cases Option.some.inj (shape.symm.trans e)
    exact ⟨rfl,guard_true bound,rfl⟩
  split_ifs at h with lt last
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,hv,he⟩ := h
    cases Option.some.inj hv
    cases Option.some.inj he
    exact ⟨_,_,_,_,hp,ha,hb,hz,rfl,info,fun _ => rfl,fun le => by omega⟩
  · obtain ⟨_,hv,he⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hv
    cases Option.some.inj he
    exact ⟨_,_,_,_,hp,ha,hb,hz,rfl,info,fun e => (last e).elim,fun le => by omega⟩
  · obtain ⟨_,hv,he⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj he
    exact ⟨_,_,_,_,hp,ha,hb,hz,rfl,info,fun e => by omega,fun _ => hv⟩

/-- A path through all semantic rows. The final payload begins at
the offset used by sampleOOD, since parseRecord consumes the full suffix. -/
theorem semantic_rows (reg : Registered d) (hl : layout d = some l)
    {start : Bytes → Hash → Option Digest} {pub : List Bytes} {sem : Bytes}
    {hash : Hash} {out : SemanticOut}
    (h : readSemanticFrom l d start pub sem hash = some out) :
    ∃ (st : ℕ → Digest) (total sample : ℕ → F) (body : ℕ → Bytes) (claims : Bytes) (c : F),
      start (sem.take 32) hash = some (st 0) ∧ st l.claimsRow = out.state ∧
      (∀ i < l.claimsRow, ∃ record a b, parseRecord d i record = some (body i) ∧
        hash (semanticInput (st i) i record) = some a ∧ hash (octets a ++ [1]) = some b ∧
        hash (octets a ++ [2]) = some (st (i+1)) ∧ ordinarySampleF b = sample i) ∧
      pub.flatten.length = publicBytes d ∧ 32 ≤ sem.length ∧
      digest (body 4) 0 = digest sem (32+5*d.protocol.preC2+5) ∧
      out.challenges = List.ofFn (fun i : Fin (d.shape.n+7) => sample i.val) ∧
      out.alpha = List.ofFn (fun i : Fin d.shape.n => sample (d.shape.n+7+i.val)) ∧
      total 0 = readF (body (d.shape.n+6)) 0 ∧
      (∀ i < d.shape.n, roundEval (body (d.shape.n+7+i)) d.protocol.sumcheckDegree
        (total i) (sample (d.shape.n+7+i)) = some (total (i+1))) ∧
      parseRecord d l.claimsRow (sem.drop (l.semanticBytes - (5+l.claimsPayload))) = some claims ∧
      decodeFSlice claims ((d.shape.nOpen+1)*d.shape.nCols) = some out.values ∧
      evaluate d pub (out.values.take (d.shape.nOpen*d.shape.nCols)) out.alpha out.challenges = some c ∧
      total d.shape.n = out.values.getD (d.shape.nOpen*d.shape.nCols+d.protocol.maskCol) 0 +
        sample (d.shape.n+6)*c := by
  obtain ⟨cols,first,last,bytes⟩ := layout_rows reg hl
  unfold readSemanticFrom at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,len,seedVal,hs,endState,loop,claims,hp,values,hv,c,hc,_,check,he⟩ := h
  have hlen := guard_true len
  have test := guard_true check
  cases Option.some.inj he
  obtain ⟨v,init,done,steps⟩ := successive_states (ok := loop) (by
    intro i s t h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_,_,_⟩,_,he⟩ := h
    cases Option.some.inj he)
  subst endState
  let n := d.shape.n
  let N := n+7+n
  have step (i : ℕ) (hi : i < N) :
      ∃ x, readRow l d i sem (v i).2.1 hash (v i).1 (v i).2.2.1 =
        some ((v (i+1)).2.1,(v (i+1)).1,x,(v (i+1)).2.2.1) ∧
        (v (i+1)).2.2.2 = (v i).2.2.2 ++ [x] := by
    have h := steps i (last.symm ▸ hi)
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨pos,s,x,y⟩,hr,he⟩ := h
    have e := ForInStep.yield.inj (Option.some.inj he)
    rw [← e]
    exact ⟨x,hr,rfl⟩
  choose! sample row append using step
  have draws := draw_list (v := fun i => (v i).2.2.2) (z := sample) (n := N)
    (by rw [init]) append
  have rows (i : ℕ) (hi : i < N) := semantic_row (row i hi)
  choose! record body absorbed block parsed ah bh adv coin info reset update using rows
  have offset (i : ℕ) (hi : i ≤ 4) : (v i).2.1 = 32+5*i := by
    induction i with
    | zero => rw [init]
    | succ i ih =>
      have sh : semShape d i = some (0,0) := by simp [semShape,show i ≤ 3 by omega]
      rw [(info i (by unfold N; omega) _ _ sh).1,ih (by omega)]
      omega
  have h4 := info 4 (by unfold N; omega) 1 32 (by rfl)
  have root : digest (body 4) 0 = digest sem (32+5*d.protocol.preC2+5) := by
    have scope := reg.2.1
    simp only [scopeOk,Bool.and_eq_true,beq_iff_eq] at scope
    rw [← parsed_body (parsed 4 (by unfold N; omega)),h4.2.2,slice,digest_drop,
      digest_take_prefix _ (by decide),digest_drop,offset _ le_rfl,show d.protocol.preC2 = 4 by omega]
  have publicLen : pub.flatten.length = publicBytes d := by
    obtain ⟨_,pubs,_⟩ := Option.bind_eq_some_iff.mp hc
    unfold checkPublics at pubs
    obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp pubs
    exact guard_true check
  have all : (v l.claimsRow).2.2.2 = List.ofFn (fun i : Fin N => sample i.val) := by
    rw [last]; exact draws
  have eta : ((v l.claimsRow).2.2.2.take l.firstRound).getD (l.firstRound-1) 0 =
      sample (n+6) := by
    rw [all,first]
    simp [List.getD, N, n]
  have tail : l.semanticBytes - (5+l.claimsPayload) = (v l.claimsRow).2.1 := by
    have shape : semShape d l.claimsRow = some (3,l.claimsPayload) := by
      rw [last,bytes]
      unfold semShape
      dsimp only
      split_ifs <;> first | rfl | omega
    have h := hp
    unfold parseRecord at h
    rw [shape, Option.bind_eq_bind,Option.bind_some] at h
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,g,_⟩ := h
    have e := (guard_true g).1
    rw [List.length_drop,hlen] at e
    omega
  refine ⟨fun i => (v i).1, fun i => (v (n+7+i)).2.2.1, sample, body, claims, c,
    by dsimp only; rw [init]; exact hs, rfl, ?_, publicLen, by omega, root, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [last] at hi
    exact ⟨_,_,_,parsed i hi,ah i hi,bh i hi,adv i hi,coin i hi⟩
  · change (v l.claimsRow).2.2.2.take l.firstRound = _
    rw [all,first]
    apply List.ext_getElem
    · simp [N,n]
    · intro i hi hi'; simp only [List.getElem_take,List.getElem_ofFn]
  · change (v l.claimsRow).2.2.2.drop l.firstRound = _
    rw [all,first]
    apply List.ext_getElem
    · simp [N,n]
    · intro i hi hi'; simp only [List.getElem_drop,List.getElem_ofFn]
  · exact (reset (n+6) (by unfold N; omega) first.symm).symm
  · intro i hi
    exact update (n+7+i) (by unfold N n; omega) (by unfold n; omega)
  · rw [tail]; exact hp
  · rw [← cols]; exact hv
  · rw [← cols]; exact hc
  · rw [eta,cols] at test
    change (v (n+7+n)).2.2.1 = _
    rw [show n+7+n = l.claimsRow from last.symm]
    exact test

#print axioms digest_drop
#print axioms digest_take_prefix
#print axioms parsed_body
#print axioms layout_rows
#print axioms semantic_row
#print axioms semantic_rows
end StarkGen.FiatShamir.Discharge.Rust
