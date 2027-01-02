import StarkGen.FiatShamir.Discharge.SemanticRows
import StarkGen.FiatShamir.Discharge.RoundValue

/-! The terminal comparison in read_semantic. Reindexing changes
the weights on trace rows and leaves the evaluator on claims unchanged. -/
open V2.Sound V2.Sound.RO
open V2.Sound.Record (excluded)
open V2.Sound.IOP.Sequential (running skip)
open V2.Sound.RO.Exchange.Strict.Sequential (readF)
open StarkGen.Bytecode StarkGen.Domain
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

theorem running_rows {n deg : ℕ} (hd : 0 < deg) (a : ℕ → Bytes)
    (x : Fin n → F) (u : ℕ → F)
    (step : ∀ i : Fin n, roundEval (a i.val) deg (u i.val) (x i) = some (u (i.val+1))) :
    semEnd a x (u 0) deg = u n := by
  cases deg with
  | zero => omega
  | succ d =>
    let raw := fun i : Fin n => skip (d := d) fun j => readF (a i.val) j.val
    suffices h : ∀ k ≤ n, running raw x (u 0) k = u k from h n le_rfl
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro le
      have lt : i < n := le
      rw [running,dite_eq_left lt,ih lt.le]
      exact round_value _ _ _ _ (step ⟨i,lt⟩)

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg

private theorem claim_cell (a : Test → ℕ → Bytes) (values : List F)
    (vals : decodeFSlice (a .ood 0) ((d.shape.nOpen+1)*d.shape.nCols) = some values)
    (i : Fin (cfgOf d).openings) (j : Fin (cfgOf d).cols) :
    values.getD (i.val*d.shape.nCols+j.val) 0 =
      answersOf d a (Fin.castLE (StarkGen.IOP.openings_le c) i) j := by
  have hi := i.isLt
  change i.val < d.shape.nOpen + (if d.protocol.zk then 1 else 0) at hi
  have bound : i.val < d.shape.nOpen + 1 := by split at hi <;> omega
  have lt := Nat.mul_le_mul_right d.shape.nCols bound
  rw [Nat.succ_mul] at lt
  have jlt : j.val < d.shape.nCols := j.isLt
  have pos : i.val*d.shape.nCols+j.val < (d.shape.nOpen+1)*d.shape.nCols := by omega
  rw [decoded_coefficients _ _ _ vals]
  simp only [answersOf, Fin.val_castLE, ite_eq_left i.isLt]
  simp [List.getD,pos]
  rfl

theorem evaluate_terminal (pub : List Bytes) (zk : ZkWeights c F G)
    (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded)
    (values alpha ch : List F) (v : F)
    (vals : decodeFSlice (a .ood 0) ((d.shape.nOpen+1)*d.shape.nCols) = some values)
    (eval : evaluate d pub (values.take (d.shape.nOpen*d.shape.nCols)) alpha ch = some v)
    (pt : (fun i : Fin d.shape.n => alpha.getD i.val 0) = w .masked)
    (coins : (fun i => ch.getD i 0) =
      chOf d.shape.n (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)) :
    values.getD (d.shape.nOpen*d.shape.nCols+d.protocol.maskCol) 0 + (show F from w .eta)*v =
      StarkGen.IOP.terminal c D₀ (coefficientAir (logicalRows reg)
        (airOf d (publicValue d pub.flatten) (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ zk))
        excluded w (answersOf d a) := by
  have mk : d.shape.nOpen < (cfgOf d).openings := by
    change _ < d.shape.nOpen + (if d.protocol.zk then 1 else 0)
    rw [ite_eq_left (challenge_count reg).2]
    exact Nat.lt_succ_self _
  have col := mask_column reg.2.1
  unfold evaluate at eval
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eval
  obtain ⟨_,_,_,_,he⟩ := eval
  cases Option.some.inj he
  rw [coins,pt]
  let x := fun i j => (values.take (d.shape.nOpen*d.shape.nCols)).getD (i*d.shape.nCols+j) 0
  let y := fun i j => if h : i < d.shape.nOpen ∧ j < (cfgOf d).cols then
    answersOf d a (Fin.castLE (StarkGen.IOP.openings_le c)
      ⟨i,lt_of_lt_of_le h.1 (nOpen_le d)⟩) ⟨j,h.2⟩ else 0
  have same (i : ℕ) (hi : i < d.shape.nOpen) (j : ℕ) (hj : j < d.shape.nCols) :
      x i j = y i j := by
    have lt := Nat.mul_le_mul_right d.shape.nCols hi
    rw [Nat.succ_mul] at lt
    have pos : i*d.shape.nCols+j < d.shape.nOpen*d.shape.nCols := by omega
    dsimp only [x,y]
    rw [dite_eq_left ⟨hi,hj⟩]
    refine Eq.trans ?_ (claim_cell d a values vals ⟨i,lt_of_lt_of_le hi (nOpen_le d)⟩ ⟨j,hj⟩)
    simp [List.getD,pos]
  let e := termEnv (publicValue d pub.flatten) (publicBit pub.flatten) (AdjoinRoot.root quintic)
    d.shape.n (chOf d.shape.n (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)) (w .masked) x
  simp only [StarkGen.IOP.terminal, coefficientAir, airOf, dite_eq_left (And.intro mk col)]
  exact congrArg₂ (· + ·) (claim_cell d a values vals ⟨_,mk⟩ ⟨_,col⟩)
    (congrArg ((show F from w .eta) * ·) (registered_reads reg e x y same))

private theorem ofFn_at {n : ℕ} (x : ℕ → F) {j : ℕ} (h : j < n) :
    (List.ofFn fun i : Fin n => x i.val).getD j 0 = x j := by
  simp only [List.getD, List.getElem?_ofFn, dite_eq_left h, Option.getD_some]

/-- Extract the exact absorbed rows. With the six semantic coin groups
read in wire order, the last running value is the terminal of the packet. -/
theorem semantic_endpoint (pub : List Bytes) (zk : ZkWeights c F G)
    {l : Layout} (hl : layout d = some l)
    {start : Bytes → Hash → Option Digest} {sem : Bytes} {hash : Hash} {out : SemanticOut}
    (ok : readSemanticFrom l d start pub sem hash = some out) :
    ∃ (st : ℕ → Digest) (sample : ℕ → F) (body : ℕ → Bytes) (claims : Bytes),
      start (sem.take 32) hash = some (st 0) ∧ st l.claimsRow = out.state ∧
      (∀ i < l.claimsRow, ∃ record a b, parseRecord d i record = some (body i) ∧
        hash (semanticInput (st i) i record) = some a ∧ hash (octets a ++ [1]) = some b ∧
        hash (octets a ++ [2]) = some (st (i+1)) ∧ ordinarySampleF b = sample i) ∧
      pub.flatten.length = publicBytes d ∧ 32 ≤ sem.length ∧
      digest (body 4) 0 = digest sem (32+5*d.protocol.preC2+5) ∧
      parseRecord d l.claimsRow (sem.drop (l.semanticBytes - (5+l.claimsPayload))) = some claims ∧
      decodeFSlice claims ((d.shape.nOpen+1)*d.shape.nCols) = some out.values ∧
      ∀ (a : Test → ℕ → Bytes) (w : StarkGen.IOP.Coins c D₀ excluded),
        a .ood 0 = claims → a .eta 0 = body (d.shape.n+6) →
        (∀ i < d.shape.n, a .masked i = body (d.shape.n+7+i)) →
        ((sample 0,sample 1),sample 2,sample 3) = w .copy →
        sample 4 = w .theta → (∀ i : Fin d.shape.n, sample (5+i.val) = (w .equality : Fin d.shape.n → F) i) →
        sample (d.shape.n+5) = w .mu → sample (d.shape.n+6) = w .eta →
        (∀ i : Fin d.shape.n, sample (d.shape.n+7+i.val) = (w .masked : Fin d.shape.n → F) i) →
        out.alpha = List.ofFn (w .masked : Fin d.shape.n → F) ∧
        semEnd (a .masked) (w .masked) (packet d reg a w).total (cfgOf d).dR =
          StarkGen.IOP.terminal c D₀ (coefficientAir (logicalRows reg)
            (airOf d (publicValue d pub.flatten) (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ zk))
            excluded w (packet d reg a w).answers := by
  obtain ⟨st,u,x,p,claims,v,seed,finish,reads,plen,slen,root,ch,alpha,init,steps,hp,vals,ev,test⟩ :=
    semantic_rows reg hl ok
  refine ⟨st,x,p,claims,seed,finish,reads,plen,slen,root,hp,vals,?_⟩
  intro a w hood heta hm copy theta eq mu eta mask
  subst claims
  have point : out.alpha = List.ofFn (w .masked : Fin d.shape.n → F) :=
    alpha.trans (congrArg List.ofFn (funext mask))
  have point' : (fun i : Fin d.shape.n => out.alpha.getD i.val 0) = w .masked := by
    funext i
    rw [alpha]
    exact (ofFn_at (fun j => x (d.shape.n+7+j)) i.isLt).trans (mask i)
  have get (i : ℕ) (hi : i < d.shape.n + 7) : out.challenges.getD i 0 = x i :=
    ch.symm ▸ ofFn_at x hi
  have coins := challenge_vector out.challenges (n := d.shape.n) (by rw [ch,List.length_ofFn])
    (w .copy) (w .theta) (w .equality) (w .mu) (w .eta)
    (by rw [get 0 (by omega),get 1 (by omega),get 2 (by omega),get 3 (by omega),copy])
    ((get 4 (by omega)).trans theta)
    (fun i => (get _ (by omega)).trans (eq i))
    ((get _ (by omega)).trans mu) ((get _ (by omega)).trans eta)
  have initial : (packet d reg a w).total = u 0 := by
    change readF (a .eta 0) 0 = _
    rw [heta,init]
  have rounds := running_rows (degree_pos reg) (a .masked) (w .masked : Fin d.shape.n → F) u
    (fun i => by rw [hm i.val i.isLt,← mask i]; exact steps i.val i.isLt)
  refine ⟨point,?_⟩
  rw [initial,rounds]
  change u d.shape.n = _
  rw [test,eta]
  exact evaluate_terminal d reg pub zk a w _ _ _ v vals ev point' coins

#print axioms semantic_endpoint
#print axioms running_rows
#print axioms evaluate_terminal
end StarkGen.FiatShamir.Discharge.Rust
