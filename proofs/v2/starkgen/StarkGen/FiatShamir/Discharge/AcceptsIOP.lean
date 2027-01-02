import StarkGen.FiatShamir.Discharge.ModeSeed
import StarkGen.FiatShamir.Discharge.OrderedCheck
import StarkGen.FiatShamir.Discharge.Played

open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust
open V2.Sound.Record (excluded)
open V2.Sound.RO.Exchange.Strict.Sequential (readG)
open StarkGen.Domain

variable (d : Description) (reg : Registered d)
local notation "c" => cfgOf d
local notation "I" => Last (depthOf d reg)
local notation "D₀" => geometry (cfgOf d) (depthOf d reg)
local notation "X₀" => GenRaw (genSchedule d reg fieldEnum)
local instance : Nonempty (StarkGen.Sample c I) := sample_exists d reg
section
variable {u : User} {N : ℕ} {fmt : SeedFormat} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg fmt fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
  (scope : Scope d)
include v ok scope

theorem accepts_mode {pub : List Bytes} {magic proof : Bytes} {r : Receipt}
    (suffix : Option Declared.Layout) (valid : ModeValid d suffix)
    (report : modeReport d fmt suffix magic pub proof z = some r) :
    ∃ (roots : GenRoots Bytes X₀) (w : StarkGen.IOP.Coins c D₀ excluded)
      (a : Test → ℕ → Bytes) (g : List G),
      r = ⟨roots.first.digest,roots.second.digest,roots.folded.digest,g,w .fold₀,w .fold₁,a .queries 0⟩ ∧
      w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0) ∧
      Played d reg v pub roots w a ∧
      GenPaths D₀ excluded w (leafLayout d reg) roots (genComplete (leafLayout d reg) roots) log ∧
      (∃ qs, qs = List.ofFn (fun j => idx (d := depthOf d reg) (StarkGen.IOP.index c D₀ excluded w j)) ∧
        wireWeighted qs (w .residual) (onFibre d reg (StarkGen.IOP.left c D₀ excluded
          (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)) w)) = 0) ∧
      StarkGen.IOP.Accept c D₀
      (coefficientAir (logicalRows reg) (airOf d (publicValue d pub.flatten)
        (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ (weightsFor d reg suffix))) excluded
      (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)) w := by
  unfold modeReport at report
  obtain ⟨l,qs,hl,scan,checked,merged⟩ := verified report
  obtain ⟨lim,m30,m31,m32,m33,m34,drop,foldDigest,len⟩ := frame_sizes hl scan
  obtain ⟨cols,_,nrows,_⟩ := layout_rows reg hl
  have count : l.claimsRow = 2*d.shape.n+7 := by omega
  let sem := slice proof 16 l.semanticBytes
  let record := sem.drop (l.semanticBytes - (5+l.claimsPayload))
  let ood := slice proof l.ood (l.inactive-l.ood)
  let boundary := slice proof l.inactive 40
  let round₀ := slice proof l.round0 240
  let round₁ := slice proof l.foldedRoot 272
  let cert := slice proof l.certificate (l.geometry-l.certificate)
  obtain ⟨out,state,pts,initial,s₁,κ,s₂,s₃,s₄,s₅,ρ,openingState,geo,lam,s₆,current,last,rs,
    read,oodRun,hfirst,hsecond,hfolded,hfinal,init,aff,kappa,alpha,beta,query,rho,geom,
    eq,batch,loop,test⟩ := execution_rows checked
  obtain ⟨st,sample,body,claims,hs,finish,rows,plen,slen,second,hp,vals,endpoint⟩ :=
    semantic_endpoint d reg pub (weightsFor d reg suffix) hl read
  obtain ⟨key,seedId,prod,h₀⟩ := mode_seed v scope plen slen hs
  rw [count] at rows finish hp oodRun
  rw [← finish] at oodRun
  obtain ⟨records,idx,steps⟩ := sem_steps v seedId rows
  obtain ⟨htheta,ftheta,_⟩ := steps 4 (by omega)
  have h₁ := theta_absorbed v scope htheta ftheta
  obtain ⟨_,c0⟩ := chain_rows v steps (chain_seed v prod key) _ le_rfl
  obtain ⟨oodId,t,fo,ht,points,distinct,_,c1⟩ := outside_draw v ok scope c0 lim hp oodRun
  obtain ⟨_,c2⟩ := chain_init v scope c1 (b := initial) init
  have pos : 0 < (cfgOf d).cols :=
    lt_of_le_of_lt (Nat.zero_le _) (StarkGen.Config.ok128_sound reg.2.2).1.base_lt
  rw [cols] at aff
  obtain ⟨_,fa,hg,_,_⟩ := affine_draw v ok scope pos m30 aff
  obtain ⟨_,fk,_⟩ := kappa_draw v ok scope m31 kappa
  obtain ⟨_,fα,_⟩ := fold₀_draw v ok scope m32 alpha
  obtain ⟨foldId,fβ,_⟩ := fold₁_draw v ok scope m33 beta
  have h₂ := folded_absorbed v scope m33 fβ.1
  obtain ⟨_,c3⟩ := chain_open v c2 (by decide) m30 fa
  obtain ⟨_,c4⟩ := chain_open v c3 (by decide) m31 fk
  obtain ⟨_,c5⟩ := chain_open v c4 (by decide) m32 fα
  obtain ⟨_,c6⟩ := chain_open v c5 (by decide) m33 fβ
  rw [← hfinal] at m34
  obtain ⟨queryId,q,fq,hq,ordered,_⟩ := query_draw v ok scope c6 m34 query
  obtain ⟨_,draws,_,_,_,hrs,_,_⟩ := certificate_draws v ok scope len loop
  let input := seedPrefix d fmt ++ pub.flatten ++ octets (digest sem 0)
  let roots : GenRoots Bytes X₀ :=
    ⟨rootEntry v seedId input 0 (digest sem 0),
      rootEntry v (idx 4) (semanticInput (st 4) 4 (records 4)) (st 4) (digest (body 4) 0),
      rootEntry v foldId (absorbInput s₃ 33 round₁) s₃ (digest round₁ 0)⟩
  let w := wireCoins d reg sample t r.affine κ r.alpha r.beta q ρ lam draws
  let x := slice proof l.openings (l.slot 0-l.openings)
  let sums := wireFolds d reg l x qs geo r.affine w
  let claim₀ := batchClaim d r.affine out.values ood (readG boundary 0) κ
  let claim₁ := finishRelationRoundG (slice proof l.round1 240) r.beta
    (finishRelationRoundG round₀ r.alpha claim₀)
  let msg := encodeG claim₁ ++ encodeG sums.2.2
  let a := wirePayload d input body claims ood boundary round₀ round₁ r.final msg cert
  have firstEq : r.first = roots.first.digest := hfirst
  have secondEq : r.second = roots.second.digest := hsecond.trans second.symm
  have foldEq : r.folded = roots.folded.digest := hfolded.trans foldDigest.symm
  have msgLen : openShape d 49 = some msg.length := by
    unfold msg
    rw [List.length_append]
    rfl
  refine ⟨roots,w,a,r.affine,?_,rfl,?_,?_⟩
  · rw [← firstEq,← secondEq,← foldEq]
    rfl
  · rw [points] at oodRun
    rw [hrs] at loop
    exact ⟨st,body,records,sample,idx,seedId,oodId,foldId,queryId,record,state,initial,
      s₁,s₂,s₃,s₄,s₅,openingState,s₆,last,r.affine,κ,r.alpha,r.beta,ρ,lam,t,q,qs,draws,
      claims,ood,boundary,round₀,round₁,r.final,msg,cert,current,claim₁+sums.2.2*toG lam,
      plen,key,prod,steps,hp,fo,ht,oodRun,init,m30,m31,m32,m33,m34,msgLen,len,aff,kappa,
      alpha,beta,fβ.1,query,fq,hq,rho,batch,loop,rfl,rfl,rfl,rfl,rfl⟩
  · rw [firstEq,secondEq,foldEq] at merged
    have order := wire_order d reg sample t r.affine κ r.alpha r.beta q ρ lam draws qs ordered
    obtain ⟨ha,term⟩ := endpoint a w rfl rfl (fun _ _ => rfl) rfl rfl (fun _ => rfl)
      rfl rfl (fun _ => rfl)
    have prop : propagated d reg a w r.affine out.values = claim₁ := by
      change finishRelationRoundG (round₁.drop 32) r.beta
        (finishRelationRoundG round₀ r.alpha claim₀) = claim₁
      rw [show round₁.drop 32 = _ from drop]
    obtain ⟨paths,decision⟩ := wire_decision d reg v ok pub suffix valid roots h₀ h₁ h₂ a w l hl magic proof scan
      qs order merged geo geom r.affine hg rfl out.values vals term distinct cert
      (fun _ => rfl) s₆ last current rs hrs eq (by rw [prop]; rfl)
      (by rw [prop]; exact loop) (by rw [points,ha] at test; exact test)
    exact ⟨paths,⟨qs,order,ordered_check d reg v ok scope m34 fq query w hq decision⟩,decision⟩

end

variable {u : User} {N : ℕ} {id : Digest} {z : Trace} {log : Log Bytes (GenRaw (genSchedule d reg fieldEnum))}
  (v : GenLift d reg (.bound id) fieldEnum u N z log)
  (ok : Clean (fun _ _ _ => False) log)
  (scope : Scope d)
include v ok scope

theorem accepts_iop {pub : List Bytes} {magic proof : Bytes} (accept : Accepts d id magic pub proof z) :
    ∃ (roots : GenRoots Bytes X₀) (w : StarkGen.IOP.Coins c D₀ excluded)
      (a : Test → ℕ → Bytes) (g : List G),
      verifyReport d id magic pub proof (fun k => z.lookup k) =
        some ⟨roots.first.digest,roots.second.digest,roots.folded.digest,g,w .fold₀,w .fold₁,a .queries 0⟩ ∧
      w .affineBatch = (fun j : Fin ((cfgOf d).cols-1) => g.getD (j.val+1) 0) ∧
      Played d reg v pub roots w a ∧
      GenPaths D₀ excluded w (leafLayout d reg) roots (genComplete (leafLayout d reg) roots) log ∧
      (∃ qs, qs = List.ofFn (fun j => idx (d := depthOf d reg) (StarkGen.IOP.index c D₀ excluded w j)) ∧
        wireWeighted qs (w .residual) (onFibre d reg (StarkGen.IOP.left c D₀ excluded
          (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)) w)) = 0) ∧
      StarkGen.IOP.Accept c D₀
      (coefficientAir (logicalRows reg) (airOf d (publicValue d pub.flatten)
        (publicBit pub.flatten) (AdjoinRoot.root quintic) D₀ (verifierZk d))) excluded
      (genFill (leafLayout d reg) (packet d reg a w) (genComplete (leafLayout d reg) roots)) w := by
  obtain ⟨r,report⟩ := accepts_report accept
  have mode : modeReport d (.bound id) none magic pub proof z = some r := by
    unfold modeReport tableFor
    rw [accept.1]
    exact report
  obtain ⟨roots,w,a,g,eq,aff,play,paths,zero,decision⟩ :=
    accepts_mode d reg v ok scope none trivial mode
  exact ⟨roots,w,a,g,report.trans (congrArg some eq),aff,play,paths,zero,decision⟩

#print axioms accepts_mode
#print axioms accepts_iop
end StarkGen.FiatShamir.Discharge.Rust
