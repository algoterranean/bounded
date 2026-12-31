import CodeScanSyntax3611
open ATG.PAResearch.Z3579
namespace ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3571
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

include P in
theorem codeclockReify3611(right:Bool)(q b n T start W s ip L k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)(hShape:shapeI2997 M q b n T start W)
 (hp:codeClockScan3611 A P right q b n T start W s ip L k h):
 Frame3378 A P q b n T (A.add start k) s ip W (atHead3555 A P H0 3 h) V:=by
 obtain ⟨he,hst,hin,hh,hhb,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hHead:leP A (atHead3555 A P H0 3 h j) T∧(M).bit (headAtI M q b n T (A.add start k) j (atHead3555 A P H0 3 h j)) W:=by
   by_cases hz:j=num M 3
   · subst j;simpa [atHead3555] using And.intro hh hhb
   · obtain ⟨u,hu,hob,hnb⟩:=hother j hj hz
     obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
     obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
     have he':u=H0 j:=((hU u hu).mp hob).trans ((hU (H0 j) h0).mp h0b).symm
     subst u;simpa [atHead3555,hz] using And.intro hu hnb
 refine ⟨hHead.1,hHead.2,?_⟩
 intro p hpT
 obtain ⟨hh',hl⟩:=hcells j p hj hpT
 exact (pairTransport3245 A P W W _ _ _ hh' hl).mp ((hBase.2.2 j hj).2.2 p hpT)

include P in
theorem codeclockRepack3611(right:Bool)(q b n T start W s ip L k h:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (he:if right then A.add L k=h else A.add k h=L)
 (hBase:Frame3378 A P q b n T start s ip W H0 V)
 (hf:Frame3378 A P q b n T (A.add start k) s ip W (atHead3555 A P H0 3 h) V):
 codeClockScan3611 A P right q b n T start W s ip L k h:=by
 have hh:=hf.2.2 (num M 3) (tapeLt3370 A P 3 (by decide))
 have hh':leP A h T∧(M).bit (headAtI M q b n T (A.add start k) (num M 3) h) W:=by
   simpa [atHead3555] using And.intro hh.1 hh.2.1
 refine ⟨he,hf.1,hf.2.1,hh'.1,hh'.2,?_,?_⟩
 · intro j hj hz
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [atHead3555,hz] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   exact pairBits3269 A P W W _ _ _ ((hBase.2.2 j hj).2.2 p hp) ((hf.2.2 j hj).2.2 p hp)

include P in
theorem actualCodeEcho3611(right:Bool)(raw:List Bool)(q b s a0:Nat)
 (n T start ip W F L N target:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M s) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=L)(hEnd:leP A (A.add start N) T)
 (hTarget:if right then A.add L N=target else A.add N target=L)
 (hRead:∀k h,ltP A k N→(if right then A.add L k=h else A.add k h=L)→
   (if right then True else h≠A.zero)∧(V (num M 3) h=num M 0∨V (num M 3) h=num M 1))
 (hTable:∀tr,tr≤1→StdLaneRow3579 raw q b s a0 3 tr s 3 0 false (fun j=>if j=3 then (if right then 2 else 0) else 1)):
 Frame3378 A P (num M q) (num M b) n T (A.add start N) (num M s) ip W
  (atHead3555 A P H0 3 target) V:=by
 let q':=num M q
 let b':=num M b
 let s':=num M s
 let ρ:=codeclockEnv3611 A L N q' b' n T start W s' ip
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:atHead3555 A P H0 3 L=H0:=by
   funext j;by_cases hj:j=num M 3 <;> simp [atHead3555,hj,hH]
 have h0:Frame3378 A P q' b' n T (A.add start A.zero) s' ip W (atHead3555 A P H0 3 L) V:=by
   rw [(C).add0,he];exact hBase
 have hEq0:if right then A.add L A.zero=L else A.add A.zero L=L:=by cases right <;> simp [(C).add0,zero_add A C]
 have hb:feval E (push A.zero ρ) (codeclockGuardD3611 right):=
   (codeclockGuardExact3611 A P right _ _ _ _ _ _ _ _ _ _ _).mpr
   (fun _=>⟨L,codeclockRepack3611 A P right q' b' n T start W s' ip L A.zero L H0 V hEq0 hBase h0⟩)
 have hstep(k:A.α)(h:feval E (push k ρ) (codeclockGuardD3611 right)):feval E (push (A.succ k) ρ) (codeclockGuardD3611 right):=by
   apply (codeclockGuardExact3611 A P right _ _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨x,hp⟩:=(codeclockGuardExact3611 A P right _ _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hEq:=hp.1
   obtain ⟨hNz,hr⟩:=hRead k x hlt hEq
   obtain ⟨tr,htr,hr'⟩ : ∃tr:Nat,tr≤1∧V (num M 3) x=num M tr := by
     rcases hr with hr|hr
     · exact ⟨0,by decide,hr⟩
     · exact ⟨1,by decide,hr⟩
   have hf:=codeclockReify3611 A P right q' b' n T start W s' ip L k x H0 V hBase hShape hp
   cases right
   · simp only [Bool.false_eq_true,if_false] at hEq hNz hTable
     obtain ⟨u,hu⟩:=(zero_or_succ A C x).resolve_left hNz
     subst x
     have hm:moveI M (A.succ u) u (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
     have hf':=laneStep3579 A P raw q b s a0 3 tr s 3 0 false (fun j=>if j=3 then 0 else 1)
       n T (A.add start k) ip W F (atHead3555 A P H0 3 (A.succ u)) (atHead3555 A P H0 3 u) V
       hs (by omega) (by decide) hTrace hi hf hInput hIp (by simpa [atHead3555] using hr') (hTable tr htr)
       (fun j _=>laneHeadMove3555 A P H0 3 0 j _ _ hm)
     rw [scEq3005 A P,←(C).addS] at hf'
     have hf'':Frame3378 A P q' b' n T (A.add start (A.succ k)) s' ip W (atHead3555 A P H0 3 u) V:=by
       simpa [laneV3555] using hf'
     have he':A.add (A.succ k) u=L:=by rw [succ_add A C,←(C).addS];exact hEq
     exact ⟨u,codeclockRepack3611 A P false q' b' n T start W s' ip L (A.succ k) u H0 V he' hBase hf''⟩
   · simp only [if_true] at hEq hTable
     have hm:moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
     have hf':=laneStep3579 A P raw q b s a0 3 tr s 3 0 false (fun j=>if j=3 then 2 else 1)
       n T (A.add start k) ip W F (atHead3555 A P H0 3 x) (atHead3555 A P H0 3 (A.succ x)) V
       hs (by omega) (by decide) hTrace hi hf hInput hIp (by simpa [atHead3555] using hr') (hTable tr htr)
       (fun j _=>laneHeadMove3555 A P H0 3 2 j _ _ hm)
     rw [scEq3005 A P,←(C).addS] at hf'
     have hf'':Frame3378 A P q' b' n T (A.add start (A.succ k)) s' ip W (atHead3555 A P H0 3 (A.succ x)) V:=by
       simpa [laneV3555] using hf'
     have he':A.add L (A.succ k)=A.succ x:=by rw [(C).addS,hEq]
     exact ⟨A.succ x,codeclockRepack3611 A P true q' b' n T start W s' ip L (A.succ k) (A.succ x) H0 V he' hBase hf''⟩
 obtain ⟨x,hp⟩:=(codeclockGuardExact3611 A P right _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (codeclockGuardD3611 right) ρ hb hstep N) (le_refl A C _)
 have hx:x=target:=by
   have hEq:=hp.1
   cases right
   · exact add_cancel_left A C _ _ N (hEq.trans hTarget.symm)
   · exact hEq.symm.trans hTarget
 subst x;exact codeclockReify3611 A P right q' b' n T start W s' ip L N target H0 V hBase hShape hp

#print axioms codeclockReify3611
#print axioms codeclockRepack3611
#print axioms actualCodeEcho3611
end ATG.PAResearch.Z3611
