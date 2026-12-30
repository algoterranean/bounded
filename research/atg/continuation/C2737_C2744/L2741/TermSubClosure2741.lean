import TermSubGuard2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem pairRead_unique {a b i u v u' v':A.α}
    (h:PairRead A P a b i u v)(h':PairRead A P a b i u' v'):u=u'∧v=v':=by
  have hh:pairVal A u v=pairVal A u' v':=h.symm.trans h'
  have he:=congrArg (unpairVal A P) hh
  rw [unpair_pairVal A P,unpair_pairVal A P] at he
  exact Prod.mk.inj he

theorem subLocal_transport {k a b k' r s u v w:A.α}(map:A.α→A.α)
    (hi:∀i,ltP A i k→ltP A (map i) k')
    (hv:∀i,ltP A i k→betaM A P r s (map i)=betaM A P a b i)
    (h:SubTermLocal A P v u k a b w):SubTermLocal A P v u k' r s w:=by
  rcases h with h|h|⟨i,x,y,hil,hr,hx,hy⟩|⟨i,j,x,y,z,t,hil,hjl,hr,hr',hx,hy⟩|⟨i,j,x,y,z,t,hil,hjl,hr,hr',hx,hy⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨map i,x,y,hi i hil,(hv i hil).trans hr,hx,hy⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨map i,map j,x,y,z,t,hi i hil,hi j hjl,
      (hv i hil).trans hr,(hv j hjl).trans hr',hx,hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨map i,map j,x,y,z,t,hi i hil,hi j hjl,
      (hv i hil).trans hr,(hv j hjl).trans hr',hx,hy⟩)))

theorem subTerm_copy_trace (n a b q d e r s w:A.α)
    (hf:SubTermTrace A P n a b w)(hg:SubTermTrace A P q d e w)
    (hcopy:copyRel A P n a b d e (A.succ q) r s):
    SubTermTrace A P (A.add n (A.succ q)) r s w:=by
  intro k hk
  rcases shifted_index_decompose A P hk with h|⟨j,hj,rfl⟩
  · obtain ⟨u,v,hr,ht⟩:=hf k h
    exact ⟨u,v,(hcopy.1 k h).trans hr,subLocal_transport A P id (fun _ hi=>hi)
      (fun i hi=>hcopy.1 i (le_trans A C _ _ _ (lt_le A _ _ hi) h)) ht⟩
  · obtain ⟨u,v,hr,ht⟩:=hg j ((lt_succ_le A C _ _).mp hj)
    exact ⟨u,v,(hcopy.2 j hj).trans hr,subLocal_transport A P (shift A n)
      (fun i hi=>add_lt_mono_left A C _ _ _ hi)
      (fun i hi=>hcopy.2 i (lt_trans A C _ _ _ hi hj)) ht⟩

theorem subTerm_append {n a b u v w:A.α}(h:SubTermTrace A P n a b w)
    (hnew:SubTermLocal A P v u (A.succ n) a b w):
    ∃r s,SubTermTrace A P (A.succ n) r s w∧PairRead A P r s (A.succ n) u v:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n (pairVal A u v)
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · obtain ⟨x,y,hr,ht⟩:=h k hle
    exact ⟨x,y,(hp k hle).trans hr,subLocal_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) ht⟩
  · exact ⟨u,v,hn,subLocal_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew⟩

theorem subTerm_var (w:A.α):SubTermGuard A P w A.zero w:=by
  obtain ⟨a,b,h⟩:=(expanded_beta A C).singleton (pairVal A A.zero w)
  have he:PairRead A P a b A.zero A.zero w:=h
  refine ⟨A.zero,a,b,?_,he⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact ⟨A.zero,w,he,Or.inl ⟨rfl,rfl⟩⟩

theorem subTerm_const (w u:A.α)(hu:TermGuard A P u):SubTermGuard A P w u u:=by
  obtain ⟨a,b,h⟩:=(expanded_beta A C).singleton (pairVal A u u)
  have he:PairRead A P a b A.zero u u:=h
  refine ⟨A.zero,a,b,?_,he⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact ⟨u,u,he,Or.inr (Or.inl ⟨rfl,hu⟩)⟩

theorem subTerm_succ {w u v:A.α}(h:SubTermGuard A P w u v):
    SubTermGuard A P w (succCodeM A u) (succCodeM A v):=by
  obtain ⟨n,a,b,h,he⟩:=h
  have hnew:SubTermLocal A P (succCodeM A v) (succCodeM A u) (A.succ n) a b w:=
    Or.inr (Or.inr (Or.inl ⟨n,u,v,lt_self_succ A C n,he,rfl,rfl⟩))
  obtain ⟨r,s,ht,he⟩:=subTerm_append A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

theorem subTerm_binary (op:A.α→A.α→A.α)(hop:op=addCodeM A∨op=mulCodeM A)
    {w u v x y:A.α}(h1:SubTermGuard A P w u v)(h2:SubTermGuard A P w x y):
    SubTermGuard A P w (op u x) (op v y):=by
  obtain ⟨n,a,b,h1,he1⟩:=h1
  obtain ⟨q,d,e,h2,he2⟩:=h2
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:SubTermTrace A P m r s w:=subTerm_copy_trace A P n a b q d e r s w h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hb:SubBinary A P op (op v y) (op u x) (A.succ m) r s:=
    ⟨n,shift A n q,u,v,x,y,hi,hj,(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2,rfl,rfl⟩
  have hnew:SubTermLocal A P (op v y) (op u x) (A.succ m) r s w:=by
    rcases hop with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
  obtain ⟨r',s',ht',he'⟩:=subTerm_append A P ht hnew
  exact ⟨A.succ m,r',s',ht',he'⟩

theorem subTerm_add {w u v x y:A.α}(h1:SubTermGuard A P w u v)(h2:SubTermGuard A P w x y):
    SubTermGuard A P w (addCodeM A u x) (addCodeM A v y):=subTerm_binary A P _ (Or.inl rfl) h1 h2
theorem subTerm_mul {w u v x y:A.α}(h1:SubTermGuard A P w u v)(h2:SubTermGuard A P w x y):
    SubTermGuard A P w (mulCodeM A u x) (mulCodeM A v y):=subTerm_binary A P _ (Or.inr rfl) h1 h2

theorem subTerm_standard (t:PATerm)(u v:Nat)(h:SubTermGuard StandardNat StandardNat_PA (gnumTerm t) u v):
    ∃s:PATerm,gnumTerm s=u∧gnumTerm (substT (instMap t) s)=v:=by
  obtain ⟨n,a,b,htrace,hfinal⟩:=h
  let N:=StandardNat;let Pn:=StandardNat_PA
  have hs (k:Nat)(hk:k≤n):∀u v,PairRead N Pn a b k u v→
      ∃s:PATerm,gnumTerm s=u∧gnumTerm (substT (instMap t) s)=v:=by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      intro u v hr
      obtain ⟨u',v',hr',hlocal⟩:=htrace k ((L2717.std_leP _ _).mpr hk)
      obtain ⟨rfl,rfl⟩:=pairRead_unique N Pn hr hr'
      rcases hlocal with ⟨hu,hv⟩|⟨hu,hv⟩|⟨i,c,d,hi,hr,he,he'⟩|
        ⟨i,j,c,d,e,f,hi,hj,hr,hs,he,he'⟩|⟨i,j,c,d,e,f,hi,hj,hr,hs,he,he'⟩
      · exact ⟨.var 0,hu.symm,hv.symm⟩
      · obtain ⟨s,hs,⟨hcl⟩⟩:=guard_standard_closed u hv
        exact ⟨s,hs,by rw [closed_subst hcl,hs,hu]⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨s,hs,ht⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) c d hr
        exact ⟨.succ s,(congrArg (succCodeM N) hs).trans he.symm,
          (congrArg (succCodeM N) ht).trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨p,hp,hp'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) c d hr
        obtain ⟨q,hq,hq'⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk) e f hs
        exact ⟨.add p q,(congrArg₂ (addCodeM N) hp hq).trans he.symm,
          (congrArg₂ (addCodeM N) hp' hq').trans he'.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨p,hp,hp'⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk) c d hr
        obtain ⟨q,hq,hq'⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk) e f hs
        exact ⟨.mul p q,(congrArg₂ (mulCodeM N) hp hq).trans he.symm,
          (congrArg₂ (mulCodeM N) hp' hq').trans he'.symm⟩
  exact hs n (Nat.le_refl n) u v hfinal

#print axioms pairRead_unique
#print axioms subLocal_transport
#print axioms subTerm_copy_trace
#print axioms subTerm_append
#print axioms subTerm_var
#print axioms subTerm_const
#print axioms subTerm_succ
#print axioms subTerm_add
#print axioms subTerm_mul
#print axioms subTerm_standard
end ATG.PAResearch.L2741
