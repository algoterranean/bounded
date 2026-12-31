import EraseSyntax3571
namespace ATG.PAResearch.Z3571
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

noncomputable def eraseV3571(V:A.α→A.α→A.α)(h a:A.α):A.α→A.α→A.α:=
 fun j p=>if CapErased3571 A P j p h a then A.zero else V j p
include P in
theorem eraseVStart3571(V:A.α→A.α→A.α)(a:A.α):eraseV3571 A P V a a=V:=by
 funext j p
 have hn:¬CapErased3571 A P j p a a:=fun h=>lt_not_le A C _ _ h.2.1 h.2.2
 simp [eraseV3571,hn]
include P in
theorem eraseVPatch3571(V:A.α→A.α→A.α)(H0:A.α→A.α)(h a:A.α)(ha:leP A (A.succ h) a):
 laneV3555 A P (atHead3555 A P H0 1 (A.succ h)) (eraseV3571 A P V (A.succ h) a) 1 0 true=
 eraseV3571 A P V h a:=by
 funext j p
 by_cases hj:j=num M 1
 · subst j
   by_cases hp:p=A.succ h
   · subst p
     have he:CapErased3571 A P (num M 1) (A.succ h) h a:=⟨rfl,lt_self_succ A C _,ha⟩
     simp [laneV3555,atHead3555,eraseV3571,he,show num M 0=A.zero from rfl]
   · by_cases hpa:leP A p a
     · by_cases hlt:ltP A h p
       · have he:CapErased3571 A P (num M 1) p h a:=⟨rfl,hlt,hpa⟩
         have hlt':ltP A (A.succ h) p:=by
           rcases (le_lt_or_eq A C _ _).mp ((succ_le_lt A C _ _).mpr hlt) with he'|he'
           · exact he'
           · exact False.elim (hp he'.symm)
         have he':CapErased3571 A P (num M 1) p (A.succ h) a:=⟨rfl,hlt',hpa⟩
         simp [laneV3555,atHead3555,eraseV3571,he,he',hp]
       · have hlt':¬ltP A (A.succ h) p:=fun he=>hlt (lt_trans A C _ _ _ (lt_self_succ A C _) he)
         simp [laneV3555,atHead3555,eraseV3571,CapErased3571, hp,hlt,hlt',hpa]
     · simp [laneV3555,atHead3555,eraseV3571,CapErased3571,hp,hpa]
 · simp [laneV3555,eraseV3571,CapErased3571,hj]

include P in
theorem eraseReify3571(q b n T start W a k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M clearCapBack3563) W H0 V)
 (hShape:shapeI2997 M q b n T start W)(hp:ErasePacket3571 A P q b n T start W a k h):
 Frame3370 A P q b n T (A.add start k) (num M clearCapBack3563) W
 (atHead3555 A P H0 1 h) (eraseV3571 A P V h a):=by
 obtain ⟨he,hst,hin,hh,hhb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have ht:leP A (atHead3555 A P H0 1 h j) T∧
   (M).bit (headAtI M q b n T (A.add start k) j (atHead3555 A P H0 1 h j)) W:=by
   by_cases hz:j=num M 1
   · subst j;simpa [atHead3555] using And.intro hh hhb
   · obtain ⟨u,hu,hob,hnb⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he':u=H0 j:=((hU u hu).mp hob).trans ((hU (H0 j) h0).mp h0b).symm
     subst u;simpa [atHead3555,hz] using And.intro hu hnb
 refine ⟨ht.1,ht.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold EraseCell3571 at hc
 by_cases he':CapErased3571 A P j p h a
 · rw [if_pos he'] at hc
   have hz:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=Or.inl ⟨rfl,hc⟩
   simpa [eraseV3571,he'] using hz
 · rw [if_neg he'] at hc
   have hOld:=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [eraseV3571,he'] using hNew
include P in
theorem eraseRepack3571(q b n T start W a k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (he:A.add k h=a)
 (hBase:Frame3370 A P q b n T start (num M clearCapBack3563) W H0 V)
 (hf:Frame3370 A P q b n T (A.add start k) (num M clearCapBack3563) W
   (atHead3555 A P H0 1 h) (eraseV3571 A P V h a)):
 ErasePacket3571 A P q b n T start W a k h:=by
 have hh:=hf.2.2 (num M 1) (tapeLt3370 A P 1 (by decide))
 have hh':leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 1) h) W:=by
   simpa [atHead3555] using And.intro hh.1 hh.2.1
 refine ⟨he,hf.1,hf.2.1,hh'.1,hh'.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   unfold EraseCell3571
   by_cases he:CapErased3571 A P j p h a
   · rw [if_pos he]
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=by
       simpa [eraseV3571,he] using (hf.2.2 j hj).2.2 p hp
     exact blankBits3555 A P _ _ hNew
   · rw [if_neg he]
     have hOld:=(hBase.2.2 j hj).2.2 p hp
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=by
       simpa [eraseV3571,he] using (hf.2.2 j hj).2.2 p hp
     exact pairBits3269 A P W W _ _ _ hOld hNew

include P in
theorem actualEraseAll3571(raw:List Bool)(n T start W F a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M clearCapBack3563) W H0 V)
 (hH:H0 (num M 1)=a)(hEnd:leP A (A.add start a) T)
 (hRead:∀h,ltP A A.zero h→leP A h a→V (num M 1) h=num M 1)
 (hTable:OCapRows3563 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.add start a) (num M clearCapBack3563) W
  (atHead3555 A P H0 1 A.zero) (eraseV3571 A P V A.zero a):=by
 let q:=num M 2202
 let b:=num M 12
 let ρ:=eraseEnv3571 A a q b n T start W
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:atHead3555 A P H0 1 a=H0:=by
   funext j;by_cases hj:j=num M 1 <;> simp [atHead3555,hj,hH]
 have h0:Frame3370 A P q b n T (A.add start A.zero) (num M clearCapBack3563) W
   (atHead3555 A P H0 1 a) (eraseV3571 A P V a a):=by
   rw [(C).add0,he,eraseVStart3571 A P];exact hBase
 have hb:feval E (push A.zero ρ) eraseGuardD3571:=
   (eraseGuardExact3571 A P _ _ _ _ _ _ _ _).mpr
     (fun _=>⟨a,eraseRepack3571 A P q b n T start W a A.zero a H0 V (zero_add A C _) hBase h0⟩)
 have hstep(k:A.α)(h:feval E (push k ρ) eraseGuardD3571):feval E (push (A.succ k) ρ) eraseGuardD3571:=by
   apply (eraseGuardExact3571 A P _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k a:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨x,hp⟩:=(eraseGuardExact3571 A P _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hEq:=hp.1
   have hne:x≠A.zero:=by intro hz;rw [hz,(C).add0] at hEq;rw [hEq] at hlt;exact lt_irrefl A C _ hlt
   obtain ⟨u,hu⟩:=(zero_or_succ A C x).resolve_left hne
   subst x
   have hxA:leP A (A.succ u) a:=by rw [←hEq];exact add_ge_right A C _ _
   have hr:=hRead _ (succ_pos A C _) hxA
   have hf:=eraseReify3571 A P q b n T start W a k (A.succ u) H0 V hBase hShape hp
   have hn:¬CapErased3571 A P (num M 1) (A.succ u) (A.succ u) a:=fun he=>lt_irrefl A C _ he.2.1
   have hr':eraseV3571 A P V (A.succ u) a (num M 1) (atHead3555 A P H0 1 (A.succ u) (num M 1))=num M 1:=by
     simpa [eraseV3571,atHead3555,hn] using hr
   have hm:moveI M (A.succ u) u (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
   have hMv:laneMoves3555 1 0 4 1=(fun j=>if j=1 then 0 else 1):=by
     funext j;by_cases he:j=1 <;> by_cases h4:j=4 <;> simp [laneMoves3555,he,h4]
   have hf':=laneStep3555 A P raw 2202 12 clearCapBack3563 1 1 clearCapBack3563 1 0 true (laneMoves3555 1 0 4 1)
     n T (A.add start k) W F (atHead3555 A P H0 1 (A.succ u)) (atHead3555 A P H0 1 u) (eraseV3571 A P V (A.succ u) a)
     (by decide) (by decide) (by decide) hTrace hi hf hr' hTable.2.2.2.2.2.2.2
     (fun j _=>by rw [hMv];exact laneHeadMove3555 A P H0 1 0 j _ _ hm)
   rw [scEq3005 A P,←(C).addS,eraseVPatch3571 A P V H0 u a hxA] at hf'
   have he':A.add (A.succ k) u=a:=by rw [succ_add A C,←(C).addS];exact hEq
   exact ⟨u,eraseRepack3571 A P q b n T start W a (A.succ k) u H0 V he' hBase hf'⟩
 obtain ⟨x,hp⟩:=(eraseGuardExact3571 A P _ _ _ _ _ _ _ _).mp
   (expanded_induction A C eraseGuardD3571 ρ hb hstep a) (le_refl A C _)
 have hx:x=A.zero:=add_cancel_left A C _ _ a (hp.1.trans ((C).add0 _).symm)
 subst x;exact eraseReify3571 A P q b n T start W a a A.zero H0 V hBase hShape hp
#print axioms eraseVStart3571
#print axioms eraseVPatch3571
#print axioms eraseReify3571
#print axioms eraseRepack3571
#print axioms actualEraseAll3571
end ATG.PAResearch.Z3571
