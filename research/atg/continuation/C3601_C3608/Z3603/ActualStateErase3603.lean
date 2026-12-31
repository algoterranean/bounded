import ClockTick3579
import StateEraseSyntax3603
namespace ATG.PAResearch.Z3603
open ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.L3378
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

noncomputable def stateEraseV3603(V:A.α→A.α→A.α)(h a:A.α):A.α→A.α→A.α:=
 fun j p=>if StateErased3603 A P j p h a then A.zero else V j p
include P in
theorem stateEraseVStart3603(V:A.α→A.α→A.α)(a:A.α):stateEraseV3603 A P V a a=V:=by
 funext j p
 have hn:¬StateErased3603 A P j p a a:=fun h=>lt_not_le A C _ _ h.2.1 h.2.2
 simp [stateEraseV3603,hn]
include P in
theorem stateEraseVPatch3603(V:A.α→A.α→A.α)(H0:A.α→A.α)(h a:A.α)(ha:leP A (A.succ h) a):
 laneV3555 A P (atHead3555 A P H0 4 (A.succ h)) (stateEraseV3603 A P V (A.succ h) a) 4 0 true=
 stateEraseV3603 A P V h a:=by
 funext j p
 by_cases hj:j=num M 4
 · subst j
   by_cases hp:p=A.succ h
   · subst p
     have he:StateErased3603 A P (num M 4) (A.succ h) h a:=⟨rfl,lt_self_succ A C _,ha⟩
     simp [laneV3555,atHead3555,stateEraseV3603,he,show num M 0=A.zero from rfl]
   · by_cases hpa:leP A p a
     · by_cases hlt:ltP A h p
       · have he:StateErased3603 A P (num M 4) p h a:=⟨rfl,hlt,hpa⟩
         have hlt':ltP A (A.succ h) p:=by
           rcases (le_lt_or_eq A C _ _).mp ((succ_le_lt A C _ _).mpr hlt) with he'|he'
           · exact he'
           · exact False.elim (hp he'.symm)
         have he':StateErased3603 A P (num M 4) p (A.succ h) a:=⟨rfl,hlt',hpa⟩
         simp [laneV3555,atHead3555,stateEraseV3603,he,he',hp]
       · have hlt':¬ltP A (A.succ h) p:=fun he=>hlt (lt_trans A C _ _ _ (lt_self_succ A C _) he)
         simp [laneV3555,atHead3555,stateEraseV3603,StateErased3603, hp,hlt,hlt',hpa]
     · simp [laneV3555,atHead3555,stateEraseV3603,StateErased3603,hp,hpa]
 · simp [laneV3555,stateEraseV3603,StateErased3603,hj]

include P in
theorem stateEraseReify3603(q b n T start W s ip a k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)
 (hShape:shapeI2997 M q b n T start W)(hp:StateErase3603 A P q b n T start W s ip a k h):
 Frame3378 A P q b n T (A.add start k) s ip W
 (atHead3555 A P H0 4 h) (stateEraseV3603 A P V h a):=by
 obtain ⟨he,hst,hin,hh,hhb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have ht:leP A (atHead3555 A P H0 4 h j) T∧
   (M).bit (headAtI M q b n T (A.add start k) j (atHead3555 A P H0 4 h j)) W:=by
   by_cases hz:j=num M 4
   · subst j;simpa [atHead3555] using And.intro hh hhb
   · obtain ⟨u,hu,hob,hnb⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he':u=H0 j:=((hU u hu).mp hob).trans ((hU (H0 j) h0).mp h0b).symm
     subst u;simpa [atHead3555,hz] using And.intro hu hnb
 refine ⟨ht.1,ht.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold StateEraseCell3603 at hc
 by_cases he':StateErased3603 A P j p h a
 · rw [if_pos he'] at hc
   have hz:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=Or.inl ⟨rfl,hc⟩
   simpa [stateEraseV3603,he'] using hz
 · rw [if_neg he'] at hc
   have hOld:=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [stateEraseV3603,he'] using hNew
include P in
theorem stateEraseRepack3603(q b n T start W s ip a k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (he:A.add k h=a)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)
 (hf:Frame3378 A P q b n T (A.add start k) s ip W
   (atHead3555 A P H0 4 h) (stateEraseV3603 A P V h a)):
 StateErase3603 A P q b n T start W s ip a k h:=by
 have hh:=hf.2.2 (num M 4) (tapeLt3370 A P 4 (by decide))
 have hh':leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 4) h) W:=by
   simpa [atHead3555] using And.intro hh.1 hh.2.1
 refine ⟨he,hf.1,hf.2.1,hh'.1,hh'.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   unfold StateEraseCell3603
   by_cases he:StateErased3603 A P j p h a
   · rw [if_pos he]
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) A.zero:=by
       simpa [stateEraseV3603,he] using (hf.2.2 j hj).2.2 p hp
     exact blankBits3555 A P _ _ hNew
   · rw [if_neg he]
     have hOld:=(hBase.2.2 j hj).2.2 p hp
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=by
       simpa [stateEraseV3603,he] using (hf.2.2 j hj).2.2 p hp
     exact pairBits3269 A P W W _ _ _ hOld hNew

include P in
theorem actualStateErase3603(raw:List Bool)(q b s a0:Nat)(n T start ip W F L N S:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M s) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 4)=L)(hTarget:A.add S N=L)(hEnd:leP A (A.add start N) T)
 (hRead:∀h,ltP A S h→leP A h L→V (num M 4) h=num M 1)
 (hTable:StdLaneRow3579 raw q b s a0 4 1 s 4 0 true (fun j=>if j=4 then 0 else 1)):
 Frame3378 A P (num M q) (num M b) n T (A.add start N) (num M s) ip W
  (atHead3555 A P H0 4 S) (stateEraseV3603 A P V S L):=by
 let q':=num M q
 let b':=num M b
 let s':=num M s
 let ρ:=clockEnv3579 A L N q' b' n T start W s' ip
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:atHead3555 A P H0 4 L=H0:=by
   funext j;by_cases hj:j=num M 4 <;> simp [atHead3555,hj,hH]
 have h0:Frame3378 A P q' b' n T (A.add start A.zero) s' ip W
   (atHead3555 A P H0 4 L) (stateEraseV3603 A P V L L):=by
   rw [(C).add0,he,stateEraseVStart3603 A P];exact hBase
 have hb:feval E (push A.zero ρ) stateEraseGuardD3603:=
   (stateEraseGuardExact3603 A P _ _ _ _ _ _ _ _ _ _ _).mpr
     (fun _=>⟨L,stateEraseRepack3603 A P q' b' n T start W s' ip L A.zero L H0 V (zero_add A C _) hBase h0⟩)
 have hstep(k:A.α)(h:feval E (push k ρ) stateEraseGuardD3603):feval E (push (A.succ k) ρ) stateEraseGuardD3603:=by
   apply (stateEraseGuardExact3603 A P _ _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨x,hp⟩:=(stateEraseGuardExact3603 A P _ _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hEq:=hp.1
   obtain ⟨hxS,hxL⟩:=leftClockRange3579 A P S N k x hlt (hEq.trans hTarget.symm)
   have hne:x≠A.zero:=fun hz=>lt_not_le A C _ _ hxS (by rw [hz];exact zero_le A C _)
   obtain ⟨u,hu⟩:=(zero_or_succ A C x).resolve_left hne
   subst x
   have hr:=hRead _ hxS (by rw [←hTarget];exact hxL)
   have huL:leP A (A.succ u) L:=by rw [←hEq];exact add_ge_right A C _ _
   have hf:=stateEraseReify3603 A P q' b' n T start W s' ip L k (A.succ u) H0 V hBase hShape hp
   have hn:¬StateErased3603 A P (num M 4) (A.succ u) (A.succ u) L:=fun he=>lt_irrefl A C _ he.2.1
   have hr':stateEraseV3603 A P V (A.succ u) L (num M 4) (atHead3555 A P H0 4 (A.succ u) (num M 4))=num M 1:=by
     simpa [stateEraseV3603,atHead3555,hn] using hr
   have hm:moveI M (A.succ u) u (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
   have hf':=laneStep3579 A P raw q b s a0 4 1 s 4 0 true (fun j=>if j=4 then 0 else 1)
     n T (A.add start k) ip W F (atHead3555 A P H0 4 (A.succ u)) (atHead3555 A P H0 4 u) (stateEraseV3603 A P V (A.succ u) L)
     hs (by omega) (by decide) hTrace hi hf hInput hIp hr' hTable
     (fun j _=>laneHeadMove3555 A P H0 4 0 j _ _ hm)
   rw [scEq3005 A P,←(C).addS,stateEraseVPatch3603 A P V H0 u L huL] at hf'
   have he':A.add (A.succ k) u=L:=by rw [succ_add A C,←(C).addS];exact hEq
   exact ⟨u,stateEraseRepack3603 A P q' b' n T start W s' ip L (A.succ k) u H0 V he' hBase hf'⟩
 obtain ⟨x,hp⟩:=(stateEraseGuardExact3603 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C stateEraseGuardD3603 ρ hb hstep N) (le_refl A C _)
 have hx:x=S:=add_cancel_left A C _ _ N (hp.1.trans (hTarget.symm.trans (add_comm A C _ _)))
 subst x;exact stateEraseReify3603 A P q' b' n T start W s' ip L N S H0 V hBase hShape hp

def OOldStateRows3603(raw:List Bool):Prop:=
 (∀tag a,tag≤2→a≤3→StdLaneRow3579 raw 2202 12 (eraseState3579 tag) a 4 1 (eraseState3579 tag) 4 0 true (fun j=>if j=4 then 0 else 1))∧
 (∀tag a,tag≤2→a≤3→StdLaneRow3579 raw 2202 12 (eraseState3579 tag) a 4 2 (destRead3595 tag) 4 0 false (fun j=>if j=4 then 2 else 1))
include P in
theorem actualOldStateErase3603(raw:List Bool)(tag a0:Nat)(n T start ip W F S N:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (eraseState3579 tag)) ip W H0 V)
 (ht:tag≤2)(ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 4)=A.add S N)(hPay:leP A (A.succ (A.add start N)) T)
 (hLeft:V (num M 4) S=num M 2)(hRead:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hRows:OOldStateRows3603 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.add start N)) (num M (destRead3595 tag)) ip W
   (atHead3555 A P H0 4 (A.succ S)) (stateEraseV3603 A P V S (A.add S N)):=by
 have hb:eraseState3579 tag<2202:=by unfold eraseState3579;omega
 have hd:destRead3595 tag<2202:=by unfold destRead3595;omega
 have hi:ltP A (A.add start N) T:=(succ_le_lt A C _ _).mp hPay
 have hf:=actualStateErase3603 A P raw 2202 12 (eraseState3579 tag) a0 n T start ip W F (A.add S N) N S H0 V
   hb hTrace hBase hInput hIp hH rfl (lt_le A _ _ hi) hRead (hRows.1 tag a0 ht ha)
 have hn:¬StateErased3603 A P (num M 4) S S (A.add S N):=fun he=>lt_irrefl A C _ he.2.1
 have hf':=laneStep3579 A P raw 2202 12 (eraseState3579 tag) a0 4 2 (destRead3595 tag) 4 0 false (fun j=>if j=4 then 2 else 1)
   n T (A.add start N) ip W F (atHead3555 A P H0 4 S) (atHead3555 A P H0 4 (A.succ S)) (stateEraseV3603 A P V S (A.add S N))
   hb (by omega) (by decide) hTrace hi hf hInput hIp (by simpa [atHead3555,stateEraseV3603,hn] using hLeft)
   (hRows.2 tag a0 ht ha)
   (fun j _=>laneHeadMove3555 A P H0 4 2 j S (A.succ S) (Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)))
 simpa [laneV3555,scEq3005 A P] using hf'
#print axioms stateEraseVStart3603
#print axioms stateEraseVPatch3603
#print axioms stateEraseReify3603
#print axioms stateEraseRepack3603
#print axioms actualStateErase3603
#print axioms actualOldStateErase3603
end ATG.PAResearch.Z3603
