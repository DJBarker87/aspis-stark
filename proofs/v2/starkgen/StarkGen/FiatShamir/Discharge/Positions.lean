import StarkGen.FiatShamir.Discharge.PrefixOpening
import StarkGen.FiatShamir.Discharge.PrefixChallenges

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
variable (scope : Scope d)

include ok scope

theorem played_positions {pub : List Bytes} (play : Played d reg v pub roots w a) :
    slice (a .copy 0) (seedPrefix d fmt).length (publicBytes d) = pub.flatten ∧
    ∀ s : Challenge d, Positioned d reg roots a w log s := by
  obtain ⟨st,body,records,sample,ids,seedId,oodId,foldId,queryId,record,state,initial,
    s₁,s₂,s₃,s₄,s₅,openingState,s₆,last,g,κ,α,β,ρ,lam,t,q,qs,rs,
    claims,ood,boundary,round₀,round₁,final,msg,cert,current,start,
    plen,key,prod,steps,hp,fo,ht,oodRun,init,m30,m31,m32,m33,m34,m49,len,aff,kappa,
    alpha,beta,ff,query,fq,hq,rho,batch,loop,first,second,folded,rfl,rfl⟩ := play
  let input := seedPrefix d fmt ++ pub.flatten ++ octets roots.first.digest
  let w := wireCoins d reg sample t g κ α β q ρ lam rs
  let a := wirePayload d input body claims ood boundary round₀ round₁ final msg cert
  refine ⟨seed_public plen _,?_⟩
  have h := prefix_challenges d reg v ok roots a w scope steps prod key first second
    rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl) rfl rfl (fun _ => rfl)
  have h0 := prefix_ood d reg v ok roots a w scope h hp fo ht rfl oodRun
  have h1 := prefix_init d reg v roots a w scope h0 init
  have pos : 0 < (cfgOf d).cols :=
    lt_of_le_of_lt (Nat.zero_le _) (StarkGen.Config.ok128_sound reg.2.2).1.base_lt
  obtain ⟨_,fa,_,_,ca⟩ := affine_draw v ok scope pos m30 aff
  have h2 := prefix_open d reg v ok roots a w scope (blockSlot .affineBatch)
    (by decide) m30 rfl (by simp only [blockSlot,Slot.stage]; decide) h1 fa rfl (by intro e; cases e) ca
  obtain ⟨_,fk,ck⟩ := kappa_draw v ok scope m31 kappa
  have h3 := prefix_open d reg v ok roots a w scope (blockSlot .kappa)
    (by decide) m31 rfl (by simp only [blockSlot,Slot.stage]; decide) h2 fk rfl (by intro e; cases e) ck
  obtain ⟨_,fα,cα⟩ := fold₀_draw v ok scope m32 alpha
  have h4 := prefix_open d reg v ok roots a w scope (blockSlot .fold₀)
    (by decide) m32 rfl (by simp only [blockSlot,Slot.stage]; decide) h3 fα rfl (by intro e; cases e) cα
  obtain ⟨k,fβ,cβ⟩ := fold₁_draw v ok scope m33 beta
  have he : k = foldId := fβ.1.1.unique ff.1
  subst k
  have h5 := prefix_open d reg v ok roots a w scope (blockSlot .fold₁)
    (by decide) m33 rfl (by simp only [blockSlot,Slot.stage]; decide) h4 fβ rfl (fun _ => folded) cβ
  have h6 := prefix_query d reg v ok roots a w scope m34 h5 query fq rfl hq
  obtain ⟨_,fr,cr⟩ := residual_draw v ok scope (by rfl) rho
  have h7 := prefix_open d reg v ok roots a w scope (blockSlot .residual)
    (r := 35) (p := []) (by decide) rfl rfl (by simp only [blockSlot,Slot.stage]; decide) h6 fr rfl (by intro e; cases e) cr
  obtain ⟨_,fb,cb⟩ := finalBatch_draw v ok scope m49 batch
  have h8 := prefix_open d reg v ok roots a w scope (blockSlot .finalBatch)
    (by decide) m49 rfl (by simp only [blockSlot,Slot.stage]; decide) h7 fb rfl (by intro e; cases e) cb
  obtain ⟨states,draws,indices,entry,_,same,rounds,_⟩ := certificate_draws v ok scope len loop
  have hd : rs = draws := List.ofFn_injective same
  subst draws
  rw [← entry] at h8
  obtain ⟨_,_,past⟩ := prefix_final d reg v ok roots a w scope len (fun _ => rfl)
    rounds h8 _ le_rfl
  exact fun s => (past s (rank_limit s)).2

#print axioms played_positions
end StarkGen.FiatShamir.Discharge.Rust
