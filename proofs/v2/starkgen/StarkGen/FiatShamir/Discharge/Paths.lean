import StarkGen.FiatShamir.Discharge.Merge
import StarkGen.FiatShamir.Discharge.LiftLeaves

/-! Transport a successful walk into the path predicate of the IOP.
The digest of a repeated folded leaf occurs once at the start of the walk. -/
open V2.Sound V2.Sound.RO
open StarkGen.Bytecode
open scoped Classical V2.Sound.Concrete
noncomputable section
namespace StarkGen.FiatShamir.Discharge.Rust

def edge (hash : Hash) (x y : Node) :=
  x.1/2 = y.1 ∧ ∃ a b, hash (branch a b) = some y.2 ∧ childAt x.1 a b = x.2

theorem level_spec (hash : Hash) (fuel : ℕ) (xs : List Node) (nodes : Bytes)
    (ys : List Node) (unused : Bytes) (asc : ascending xs)
    (ok : parentLevel hash fuel xs nodes = some (ys,unused)) :
    ascending ys ∧ (∀ x ∈ xs, ∃ y ∈ ys, edge hash x y) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, x.1/2 = y.1) := by
  induction fuel generalizing xs nodes ys unused with
  | zero =>
    cases xs with
    | nil =>
      cases Option.some.inj ok
      simp [ascending]
    | cons => contradiction
  | succ n ih =>
    cases xs with
    | nil =>
      cases Option.some.inj ok
      simp [ascending]
    | cons p xs =>
      obtain ⟨i,a⟩ := p
      rw [parentLevel] at ok
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨l,r,tail,rem⟩,hc,v,hv,⟨ps,u⟩,hp,out⟩ := ok
      obtain ⟨ha,high,below⟩ := children_spec i a xs nodes asc hc
      obtain ⟨sorted,up,down⟩ := ih tail rem ps u ha hp
      have sub : ∀ x ∈ tail, x ∈ (i,a)::xs := by
        unfold children at hc
        split at hc
        · split at hc
          · cases Option.some.inj hc
            exact fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          · rw [(singleton_child _ _ _ _ hc).1]
            exact fun _ h => List.mem_cons_of_mem _ h
        · rw [(singleton_child _ _ _ _ hc).1]
          exact fun _ h => List.mem_cons_of_mem _ h
      have out' : ((i/2,v)::ps,u) = (ys,unused) := Option.some.inj out
      cases out'
      refine ⟨List.pairwise_cons.mpr ⟨?_,sorted⟩,?_,?_⟩
      · intro y hy
        obtain ⟨x,hx,e⟩ := down _ hy
        exact (high x hx).trans_eq e
      · intro x hx
        rcases below _ hx with ht|⟨e,h⟩
        · obtain ⟨y,hy,ed⟩ := up _ ht
          exact ⟨y,List.mem_cons_of_mem _ hy,ed⟩
        · exact ⟨_,List.mem_cons_self,e,l,r,hv,h⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨_,List.mem_cons_self,rfl⟩
        obtain ⟨x,hx,e⟩ := down _ hy
        exact ⟨x,sub x hx,e⟩

variable (d : Description) (fmt : SeedFormat) (t : Trace)

theorem byte_entry {x : Bytes} {r : Digest} (h : t.lookup x = some r) :
    (parse d fmt x,r,()) ∈ byteLog d fmt t :=
  List.mem_map.mpr ⟨(x,r),lookup_mem _ _ _ h,rfl⟩

theorem walk_path (root : Digest) (steps : List ℕ) (xs : List Node) (nodes unused : Bytes)
    (asc : ascending xs)
    (ok : steps.foldlM (fun acc _ => parentLevel (fun x => t.lookup x)
      acc.1.length acc.1 acc.2) (xs,nodes) = some ([(0,root)],unused))
    (p : Node) (hp : p ∈ xs) (bs : List Bool) (v : Bytes)
    (op : Opens (byteLog d fmt t) p.2 bs v) :
    Opens (byteLog d fmt t) root (pathBits steps.length p.1 ++ bs) v := by
  induction steps generalizing xs nodes p bs with
  | nil =>
    cases Option.some.inj ok
    obtain rfl := List.mem_singleton.mp hp
    simpa [pathBits] using op
  | cons i steps ih =>
    rw [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨ys,rem⟩,h,hs⟩ := ok
    obtain ⟨ha,hup,_⟩ := level_spec _ _ _ _ _ _ asc h
    obtain ⟨q,hq,e,a,b,hh,child⟩ := hup p hp
    rw [List.length_cons,pathBits_step,List.append_assoc,e]
    apply ih ys rem ha hs q hq (p.1.testBit 0 :: bs)
    rw [Opens]
    have mem := byte_entry d fmt t hh
    rw [parse_parent] at mem
    exact ⟨a,b,(),mem,by rw [← child] at op; exact op⟩

theorem tree_path (l : Layout) (x : Bytes) (qs : List ℕ) (root : Digest) (tree : ℕ)
    {out : Digest} (run : walkTree d l x qs root tree (fun k => t.lookup k) = some out)
    (u i : ℕ) (key : (u,i) ∈ mergedKeys qs) (hl : leaf d (leafAt l x tree i)) :
    Opens (byteLog d fmt t) root (pathBits (treeLevels d) (leafNumber tree u))
      (leafAt l x tree i) := by
  unfold walkTree at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨xs,hx,_,_,⟨ys,unused⟩,hy,h⟩ := run
  obtain ⟨asc,_,seen⟩ := collect_sorted l x tree (fun k => t.lookup k)
    (mergedKeys qs) [] xs (by simp [descending]) hx
  obtain ⟨v,hv,mem⟩ := seen u i key
  have he : ys = [(0,root)] := by
    by_contra ne
    simp [guard,ne] at h
  subst ys
  have e := byte_entry d fmt t hv
  rw [parse_leaf d fmt hl] at e
  have op : Opens (byteLog d fmt t) v [] (leafAt l x tree i) := ⟨(),e⟩
  have res := walk_path d fmt t root (List.range (treeLevels d)) xs _ unused asc hy
    (leafNumber tree u,v) mem [] _ op
  simpa using res

#print axioms level_spec
#print axioms walk_path
#print axioms tree_path
end StarkGen.FiatShamir.Discharge.Rust
