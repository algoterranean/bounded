import DepthFormulaGuard2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2589 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem triple_unique {a b i d u v d' u' v':A.α}
    (h:TripleRead A P a b i d u v)(h':TripleRead A P a b i d' u' v'):d=d'∧u=u'∧v=v':=by
  have h₁:pairVal A d (pairVal A u v)=pairVal A d' (pairVal A u' v'):=h.symm.trans h'
  have h₂:=congrArg (unpairVal A P) h₁
  rw [unpair_pairVal A P,unpair_pairVal A P] at h₂
  obtain ⟨hd,huv⟩:=Prod.mk.inj h₂
  have h₃:=congrArg (unpairVal A P) huv
  rw [unpair_pairVal A P,unpair_pairVal A P] at h₃
  exact ⟨hd,Prod.mk.inj h₃⟩

theorem depthForm_transport {k a b k' r s u v w δ:A.α}(map:A.α→A.α)
    (hi:∀i,ltP A i k→ltP A (map i) k')
    (hv:∀i,ltP A i k→betaM A P r s (map i)=betaM A P a b i)
    (h:DepthFormLocal A P v u k a b w δ):DepthFormLocal A P v u k' r s w δ:=by
  rcases h with h|⟨i,x,y,hil,hr,hx,hy⟩|⟨i,j,x,y,z,t,hil,hjl,hr,hr',hx,hy⟩|⟨i,x,y,hil,hr,hx,hy⟩|⟨i,x,y,hil,hr,hx,hy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨map i,x,y,hi i hil,(hv i hil).trans hr,hx,hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨map i,map j,x,y,z,t,hi i hil,hi j hjl,
      (hv i hil).trans hr,(hv j hjl).trans hr',hx,hy⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨map i,x,y,hi i hil,(hv i hil).trans hr,hx,hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨map i,x,y,hi i hil,(hv i hil).trans hr,hx,hy⟩)))

theorem depthForm_copy_trace (n a b q d e r s w:A.α)
    (hf:DepthFormTrace A P n a b w)(hg:DepthFormTrace A P q d e w)
    (hcopy:copyRel A P n a b d e (A.succ q) r s):
    DepthFormTrace A P (A.add n (A.succ q)) r s w:=by
  intro k hk
  rcases shifted_index_decompose A P hk with h|⟨j,hj,rfl⟩
  · obtain ⟨δ,u,v,hr,ht⟩:=hf k h
    exact ⟨δ,u,v,(hcopy.1 k h).trans hr,depthForm_transport A P id (fun _ hi=>hi)
      (fun i hi=>hcopy.1 i (le_trans A C _ _ _ (lt_le A _ _ hi) h)) ht⟩
  · obtain ⟨δ,u,v,hr,ht⟩:=hg j ((lt_succ_le A C _ _).mp hj)
    exact ⟨δ,u,v,(hcopy.2 j hj).trans hr,depthForm_transport A P (shift A n)
      (fun i hi=>add_lt_mono_left A C _ _ _ hi)
      (fun i hi=>hcopy.2 i (lt_trans A C _ _ _ hi hj)) ht⟩

theorem depthForm_append {n a b u v w δ:A.α}(h:DepthFormTrace A P n a b w)
    (hnew:DepthFormLocal A P v u (A.succ n) a b w δ):
    ∃r s,DepthFormTrace A P (A.succ n) r s w∧TripleRead A P r s (A.succ n) δ u v:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n (pairVal A δ (pairVal A u v))
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · obtain ⟨d,x,y,hr,ht⟩:=h k hle
    exact ⟨d,x,y,(hp k hle).trans hr,depthForm_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) ht⟩
  · exact ⟨δ,u,v,hn,depthForm_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew⟩

theorem depthForm_atom {δ w u v x y:A.α}(h1:DepthTermGuard A P δ w u v)(h2:DepthTermGuard A P δ w x y):
    DepthFormGuard A P δ w (eqCodeM A u x) (eqCodeM A v y):=by
  obtain ⟨a,b,h⟩:=(expanded_beta A C).singleton (pairVal A δ (pairVal A (eqCodeM A u x) (eqCodeM A v y)))
  have he:TripleRead A P a b A.zero δ (eqCodeM A u x) (eqCodeM A v y):=h
  refine ⟨A.zero,a,b,?_,he⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact ⟨δ,_,_,he,Or.inl ⟨u,v,x,y,h1,h2,rfl,rfl⟩⟩

theorem depthForm_unary (op next:A.α→A.α)
    (hop:(op=negM A∧next=id)∨(op=allM A∧next=A.succ)∨(op=exCodeM A∧next=A.succ))
    {δ w u v:A.α}(h:DepthFormGuard A P (next δ) w u v):
    DepthFormGuard A P δ w (op u) (op v):=by
  obtain ⟨n,a,b,h,he⟩:=h
  have hu:DepthUnary A P op next (op v) (op u) (A.succ n) a b δ:=
    ⟨n,u,v,lt_self_succ A C n,he,rfl,rfl⟩
  have hnew:DepthFormLocal A P (op v) (op u) (A.succ n) a b w δ:=by
    rcases hop with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hu)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hu)))
  obtain ⟨r,s,ht,he⟩:=depthForm_append A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

theorem depthForm_neg {δ w u v:A.α}(h:DepthFormGuard A P δ w u v):DepthFormGuard A P δ w (negM A u) (negM A v):=
  depthForm_unary A P _ id (Or.inl ⟨rfl,rfl⟩) h
theorem depthForm_all {δ w u v:A.α}(h:DepthFormGuard A P (A.succ δ) w u v):DepthFormGuard A P δ w (allM A u) (allM A v):=
  depthForm_unary A P _ A.succ (Or.inr (Or.inl ⟨rfl,rfl⟩)) h
theorem depthForm_ex {δ w u v:A.α}(h:DepthFormGuard A P (A.succ δ) w u v):DepthFormGuard A P δ w (exCodeM A u) (exCodeM A v):=
  depthForm_unary A P _ A.succ (Or.inr (Or.inr ⟨rfl,rfl⟩)) h

theorem depthForm_imp {δ w u v x y:A.α}(h1:DepthFormGuard A P δ w u v)(h2:DepthFormGuard A P δ w x y):
    DepthFormGuard A P δ w (impM A u x) (impM A v y):=by
  obtain ⟨n,a,b,h1,he1⟩:=h1
  obtain ⟨q,d,e,h2,he2⟩:=h2
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:DepthFormTrace A P m r s w:=depthForm_copy_trace A P n a b q d e r s w h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hnew:DepthFormLocal A P (impM A v y) (impM A u x) (A.succ m) r s w δ:=Or.inr (Or.inr (Or.inl
    ⟨n,shift A n q,u,v,x,y,hi,hj,(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2,rfl,rfl⟩))
  obtain ⟨r',s',ht',he'⟩:=depthForm_append A P ht hnew
  exact ⟨A.succ m,r',s',ht',he'⟩

-- Exact standard reconstruction for arbitrary nested quantifiers at
-- arbitrary standard de Bruijn depth, not only quantifier-free bodies.
theorem depthForm_standard (t:PATerm)(ht:ClosedTerm t)(δ u v:Nat)
    (h:DepthFormGuard StandardNat StandardNat_PA δ (gnumTerm t) u v):
    ∃f:DFormula,gnumDF f=u∧gnumDF (substF (underN (instMap t) δ) f)=v:=by
  obtain ⟨n,a,b,htrace,hfinal⟩:=h
  let N:=StandardNat;let Pn:=StandardNat_PA
  have hs (k:Nat)(hk:k≤n):∀(d u v:Nat),TripleRead N Pn a b k d u v→
      ∃f:DFormula,gnumDF f=u∧gnumDF (substF (underN (instMap t) d) f)=v:=by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro d u v hr
      obtain ⟨d',u',v',hr',hlocal⟩:=htrace k ((L2717.std_leP _ _).mpr hk)
      obtain ⟨rfl,rfl,rfl⟩:=triple_unique N Pn hr hr'
      rcases hlocal with ⟨s,z,r,q,hs,hr,he,he'⟩|⟨i,c,e,hi,hr,he,he'⟩|
        ⟨i,j,c,e,f,g,hi,hj,hr,hs,he,he'⟩|⟨i,c,e,hi,hr,he,he'⟩|⟨i,c,e,hi,hr,he,he'⟩
      · obtain ⟨s,hs,hs'⟩:=depthTerm_standard t ht d s z hs
        obtain ⟨r,hr,hr'⟩:=depthTerm_standard t ht d r q hr
        exact ⟨.eq s r,(congrArg₂ (eqCodeM N) hs hr).trans he.symm,
          (congrArg₂ (eqCodeM N) hs' hr').trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨s,hs,ht'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) d c e hr
        exact ⟨.neg s,(congrArg (negM N) hs).trans he.symm,(congrArg (negM N) ht').trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨p,hp,hp'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) d c e hr
        obtain ⟨q,hq,hq'⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk) d f g hs
        exact ⟨.imp p q,(congrArg₂ (impM N) hp hq).trans he.symm,
          (congrArg₂ (impM N) hp' hq').trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨s,hs,ht'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) (d+1) c e hr
        exact ⟨.all s,(congrArg (allM N) hs).trans he.symm,(congrArg (allM N) ht').trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨s,hs,ht'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) (d+1) c e hr
        exact ⟨.ex s,(congrArg (exCodeM N) hs).trans he.symm,(congrArg (exCodeM N) ht').trans he'.symm⟩
  exact hs n (Nat.le_refl n) δ u v hfinal

#print axioms triple_unique
#print axioms depthForm_copy_trace
#print axioms depthForm_atom
#print axioms depthForm_neg
#print axioms depthForm_all
#print axioms depthForm_ex
#print axioms depthForm_imp
#print axioms depthForm_standard
end ATG.PAResearch.L2765
