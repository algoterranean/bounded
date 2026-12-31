import ReverseSyntax3547
namespace ATG.PAResearch.Z3547
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Local semantic reification only; the induction packet uses literal
-- existential position and actual original source trit bits, not this function.
noncomputable def revLookup3547(L p:A.α):A.α:=
 if h:∃u,A.add p u=A.succ L then Classical.choose h else A.zero
include P in
theorem revLookupExact3547(L p u:A.α)(he:A.add p u=A.succ L):revLookup3547 A L p=u:=by
 have h:∃v,A.add p v=A.succ L:=⟨u,he⟩
 unfold revLookup3547
 rw [dif_pos h]
 exact add_cancel_left A C _ _ p ((Classical.choose_spec h).trans he.symm)

noncomputable def revV3547(V:A.α→A.α→A.α)(L k:A.α):A.α→A.α→A.α:=fun j p=>
 if Copied3547 A P j p k then V A.zero (revLookup3547 A L p) else V j p

include P in
theorem revVZero3547(V:A.α→A.α→A.α)(L:A.α):revV3547 A P V L A.zero=V:=by
 funext j p
 have h:¬Copied3547 A P j p A.zero:=fun hc=>lt_not_le A C _ _ hc.2.1 hc.2.2
 simp [revV3547,h]

include P in
theorem revVPatch3547(V:A.α→A.α→A.α)(L k x:A.α)(H0:A.α→A.α)(tr:Nat)
 (he:A.add k x=L)(htr:V A.zero x=num M tr):
 copyV3539 A P (twoHeads3539 A P H0 x (A.succ k)) (revV3547 A P V L k) tr true=
 revV3547 A P V L (A.succ k):=by
 funext j p
 by_cases hJ:j=num M 3
 · subst j
   have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
   by_cases hp:p=A.succ k
   · subst p
     have hC:Copied3547 A P (num M 3) (A.succ k) (A.succ k):=⟨rfl,succ_pos A C _,le_refl A C _⟩
     have hpos:A.add (A.succ k) x=A.succ L:=by rw [succ_add A C,he]
     simp [copyV3539,twoHeads3539,hn,revV3547,hC,revLookupExact3547 A P L (A.succ k) x hpos,htr]
   · by_cases hpos:ltP A A.zero p
     · by_cases hle:leP A p k
       · have hC:Copied3547 A P (num M 3) p k:=⟨rfl,hpos,hle⟩
         have hC':Copied3547 A P (num M 3) p (A.succ k):=⟨rfl,hpos,le_trans A C _ _ _ hle (lt_le A _ _ (lt_self_succ A C _))⟩
         simp [copyV3539,twoHeads3539,hn,hp,revV3547,hC,hC']
       · have hnot:¬leP A p (A.succ k):=by
           intro h;rcases (le_succ_cases A C _ _).mp h with hs|hs
           · exact hle hs
           · exact hp hs
         have hC:¬Copied3547 A P (num M 3) p k:=fun h=>hle h.2.2
         have hC':¬Copied3547 A P (num M 3) p (A.succ k):=fun h=>hnot h.2.2
         simp [copyV3539,twoHeads3539,hn,hp,revV3547,hC,hC']
     · have hC:¬Copied3547 A P (num M 3) p k:=fun h=>hpos h.2.1
       have hC':¬Copied3547 A P (num M 3) p (A.succ k):=fun h=>hpos h.2.1
       simp [copyV3539,twoHeads3539,hn,hp,revV3547,hC,hC']
 · have hC:¬Copied3547 A P j p k:=fun h=>hJ h.1
   have hC':¬Copied3547 A P j p (A.succ k):=fun h=>hJ h.1
   simp [copyV3539,hJ,revV3547,hC,hC']

-- Reify the entire exact current native frame from literal reverse packet.
include P in
theorem reverseReify3547(q b n T start W L k x:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M ecopy3539) W H0 V)
 (hShape:shapeI2997 M q b n T start W)
 (hp:ReversePacket3547 A P q b n T start W L k x):
 Frame3370 A P q b n T (A.add start k) (num M ecopy3539) W
   (twoHeads3539 A P H0 x (A.succ k)) (revV3547 A P V L k):=by
 obtain ⟨he,hst,hin,hx,hxb,hk,hkb,hother,hcells⟩:=hp
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hh:leP A (twoHeads3539 A P H0 x (A.succ k) j) T∧
     (M).bit (headAtI M q b n T (A.add start k) j (twoHeads3539 A P H0 x (A.succ k) j)) W:=by
   by_cases hz:j=A.zero
   · subst j;simpa [twoHeads3539] using And.intro hx hxb
   · by_cases h3:j=num M 3
     · subst j;simpa [twoHeads3539,hn] using And.intro hk hkb
     · obtain ⟨h,ht,hOld,hNew⟩:=hother j hj hz h3
       obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
       obtain ⟨_,_,_,hu⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
       have he':h=H0 j:=((hu h ht).mp hOld).trans ((hu (H0 j) h0).mp h0b).symm
       subst h;simpa [twoHeads3539,hz,h3] using And.intro ht hNew
 refine ⟨hh.1,hh.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold ReverseCell3547 at hc
 by_cases hC:Copied3547 A P j p k
 · rw [if_pos hC] at hc
   obtain ⟨u,hu,huT,hPair⟩:=hc
   have hOld:pairAtI M W (cellAtI M q b n T start A.zero u) (V A.zero u):=
     (hBase.2.2 A.zero (tapeLt3370 A P 0 (by decide))).2.2 u huT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V A.zero u):=
     (pairTransport3245 A P W W _ _ _ hPair.1 hPair.2).mp hOld
   simpa [revV3547,hC,revLookupExact3547 A P L p u hu] using hNew
 · rw [if_neg hC] at hc
   have hOld:pairAtI M W (cellAtI M q b n T start j p) (V j p):=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [revV3547,hC] using hNew

-- Conversely the genuine physical frame gives the literal packet.
include P in
theorem reverseRepack3547(q b n T start W L k x:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M ecopy3539) W H0 V)
 (hf:Frame3370 A P q b n T (A.add start k) (num M ecopy3539) W
   (twoHeads3539 A P H0 x (A.succ k)) (revV3547 A P V L k))
 (he:A.add k x=L)(hk:leP A k L)(hL:leP A (A.succ L) T):
 ReversePacket3547 A P q b n T start W L k x:=by
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have h0:=hf.2.2 A.zero (tapeLt3370 A P 0 (by decide))
 have h3:=hf.2.2 (num M 3) (tapeLt3370 A P 3 (by decide))
 have hx:leP A x T∧(M).bit (headAtI M q b n T (A.add start k) A.zero x) W:=by
   simpa [twoHeads3539] using And.intro h0.1 h0.2.1
 have hK:leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 3) (A.succ k)) W:=by
   simpa [twoHeads3539,hn] using And.intro h3.1 h3.2.1
 refine ⟨he,hf.1,hf.2.1,hx.1,hx.2,hK.1,hK.2,?_,?_⟩
 · intro j hj hz h3'
   have ho:=hBase.2.2 j hj
   have hn':=(hf.2.2 j hj).2.1
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [twoHeads3539,hz,h3'] using hn'
 · intro j p hj hpT
   unfold ReverseCell3547
   by_cases hC:Copied3547 A P j p k
   · rw [if_pos hC]
     have hpL:leP A p (A.succ L):=le_trans A C _ _ _ (le_trans A C _ _ _ hC.2.2 hk) (lt_le A _ _ (lt_self_succ A C _))
     obtain ⟨u,hu⟩:=hpL
     have huT:leP A u T:=le_trans A C _ _ _ (by rw [←hu];exact add_ge_right A C _ _) hL
     have hOld:pairAtI M W (cellAtI M q b n T start A.zero u) (V A.zero u):=
       (hBase.2.2 A.zero (tapeLt3370 A P 0 (by decide))).2.2 u huT
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V A.zero u):=by
       simpa [revV3547,hC,revLookupExact3547 A P L p u hu] using (hf.2.2 j hj).2.2 p hpT
     exact ⟨u,hu,huT,pairBits3269 A P W W _ _ _ hOld hNew⟩
   · rw [if_neg hC]
     have hOld:=(hBase.2.2 j hj).2.2 p hpT
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=by
       simpa [revV3547,hC] using (hf.2.2 j hj).2.2 p hpT
     exact pairBits3269 A P W W _ _ _ hOld hNew

#print axioms revLookupExact3547
#print axioms revVZero3547
#print axioms revVPatch3547
#print axioms reverseReify3547
#print axioms reverseRepack3547
end ATG.PAResearch.Z3547
namespace ATG.PAResearch.Z3547
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

include P in
theorem reverseActualStep3547(raw:List Bool)(n T start W F L k x:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M ecopy3539) W H0 V)
 (hEnd:leP A (A.add start L) T)(hL:leP A (A.succ L) T)
 (hRead:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧V A.zero h=num M tr)
 (hTable:OCopyRows3539 raw)(hk:ltP A k L)
 (hp:ReversePacket3547 A P (num M 2202) (num M 12) n T start W L k x):
 ∃x',ReversePacket3547 A P (num M 2202) (num M 12) n T start W L (A.succ k) x':=by
 have hStart:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) hEnd
 have hShape:=hTrace.shape start hStart
 have hrow:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hEnd
 have hf:=reverseReify3547 A P _ _ n T start W L k x H0 V hBase hShape hp
 have he:=hp.1
 have hne:x≠A.zero:=by intro hz;rw [hz,(C).add0] at he;rw [he] at hk;exact lt_irrefl A C _ hk
 obtain ⟨u,hu⟩:=(zero_or_succ A C x).resolve_left hne
 subst x
 have hnewEq:A.add (A.succ k) u=L:=by rw [succ_add A C,←(C).addS];exact he
 have hxL:leP A (A.succ u) L:=by rw [←he];exact add_ge_right A C _ _
 obtain ⟨tr,htr,hread⟩:=hRead _ (succ_pos A C _) hxL
 have hn:num M 0≠num M 3:=by intro h;have he':=numInj2981 A P h;omega
 have htr':revV3547 A P V L k (num M 0) (twoHeads3539 A P H0 (A.succ u) (A.succ k) (num M 0))=num M tr:=by
   have hC:¬Copied3547 A P A.zero (A.succ u) k:=fun h=>hn (show num M 0=num M 3 from h.1)
   simpa [revV3547,twoHeads3539,hC,show num M 0=A.zero from rfl] using hread
 have hmL:moveI M (A.succ u) u (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hmR:moveI M (A.succ k) (A.succ (A.succ k)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hf':=copyStep3539 A P raw 2202 12 ecopy3539 tr ecopy3539 tr 0 2 true n T (A.add start k) W F
   (twoHeads3539 A P H0 (A.succ u) (A.succ k)) (twoHeads3539 A P H0 u (A.succ (A.succ k)))
   (revV3547 A P V L k) (by decide) (by decide) hTrace hrow hf htr' (hTable.2.2.2.1 tr htr)
   (fun j _=>twoHeadMove3539 A P H0 _ _ _ _ 0 2 j hmL hmR)
 rw [scEq3005 A P,←(C).addS,revVPatch3547 A P V L k (A.succ u) H0 tr he hread] at hf'
 exact ⟨u,reverseRepack3547 A P _ _ n T start W L (A.succ k) u H0 V hBase hf' hnewEq ((succ_le_lt A C _ _).mpr hk) hL⟩

-- Literal PA induction: every copied prefix in the actual same history.
include P in
theorem actualReverseAll3547(raw:List Bool)(n T start W F L:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M ecopy3539) W H0 V)
 (hHead0:H0 A.zero=L)(hHead3:H0 (num M 3)=A.succ A.zero)
 (hEnd:leP A (A.add start L) T)(hL:leP A (A.succ L) T)
 (hRead:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧V A.zero h=num M tr)
 (hTable:OCopyRows3539 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.add start L) (num M ecopy3539) W
    (twoHeads3539 A P H0 A.zero (A.succ L)) (revV3547 A P V L L):=by
 let q:=num M 2202
 let b:=num M 12
 let ρ:=reverseEnv3547 A L q b n T start W
 have heH:twoHeads3539 A P H0 L (A.succ A.zero)=H0:=by
   funext j
   by_cases hz:j=A.zero
   · subst j;simp [twoHeads3539,hHead0]
   · by_cases h3:j=num M 3
     · subst j;simp [twoHeads3539,hz,hHead3]
     · simp [twoHeads3539,hz,h3]
 have hbase':Frame3370 A P q b n T (A.add start A.zero) (num M ecopy3539) W
     (twoHeads3539 A P H0 L (A.succ A.zero)) (revV3547 A P V L A.zero):=by
   rw [(C).add0,heH,revVZero3547 A P];exact hBase
 have hb:feval E (push A.zero ρ) reverseGuardD3547:=
   (reverseGuardExact3547 A P _ _ _ _ _ _ _ _).mpr (fun _=>⟨L,reverseRepack3547 A P q b n T start W L A.zero L H0 V hBase hbase' (zero_add A C _) (zero_le A C _) hL⟩)
 have hs(k:A.α)(h:feval E (push k ρ) reverseGuardD3547):feval E (push (A.succ k) ρ) reverseGuardD3547:=by
   apply (reverseGuardExact3547 A P _ _ _ _ _ _ _ _).mpr
   intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   obtain ⟨x,hp⟩:=(reverseGuardExact3547 A P _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   exact reverseActualStep3547 A P raw n T start W F L k x H0 V hTrace hBase hEnd hL hRead hTable hlt hp
 obtain ⟨x,hp⟩:=(reverseGuardExact3547 A P _ _ _ _ _ _ _ _).mp
   (expanded_induction A C reverseGuardD3547 ρ hb hs L) (le_refl A C _)
 have hx:x=A.zero:=add_cancel_left A C _ _ L (hp.1.trans ((C).add0 _).symm)
 subst x
 have hStart:leP A start T:=le_trans A C _ _ _ (add_ge_left A _ _) hEnd
 exact reverseReify3547 A P q b n T start W L L A.zero H0 V hBase (hTrace.shape start hStart) hp

noncomputable def exitV3547(H0:A.α→A.α)(V:A.α→A.α→A.α)(L:A.α):A.α→A.α→A.α:=
 copyV3539 A P (twoHeads3539 A P H0 A.zero (A.succ L)) (revV3547 A P V L L) 2 true

include P in
theorem actualReverseExit3547(raw:List Bool)(n T start W F L:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M ecopy3539) W H0 V)
 (hHead0:H0 A.zero=L)(hHead3:H0 (num M 3)=A.succ A.zero)
 (hPaid:leP A (A.succ (A.add start L)) T)
 (hRead:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧V A.zero h=num M tr)
 (hLeft:V A.zero A.zero=num M 2)(hTable:OCopyRows3539 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ (A.add start L)) (num M copyExit3539) W
   (twoHeads3539 A P H0 A.zero L) (exitV3547 A P H0 V L):=by
 have hEnd:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C (A.add start L))) hPaid
 have hL:leP A (A.succ L) T:=by
   apply le_trans A C _ _ _ _ hPaid
   rw [←(C).addS];exact add_ge_right A C _ _
 have hf:=actualReverseAll3547 A P raw n T start W F L H0 V hTrace hBase hHead0 hHead3 hEnd hL hRead hTable
 have hC:¬Copied3547 A P A.zero A.zero L:=fun h=>lt_irrefl A C _ h.2.1
 have ht:revV3547 A P V L L (num M 0) (twoHeads3539 A P H0 A.zero (A.succ L) (num M 0))=num M 2:=by
   simpa [revV3547,twoHeads3539,hC,show num M 0=A.zero from rfl] using hLeft
 have hm0:moveI M A.zero A.zero (num M 1):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hm3:moveI M (A.succ L) L (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hf':=copyStep3539 A P raw 2202 12 ecopy3539 2 copyExit3539 2 1 0 true n T (A.add start L) W F
   (twoHeads3539 A P H0 A.zero (A.succ L)) (twoHeads3539 A P H0 A.zero L) (revV3547 A P V L L)
   (by decide) (by decide) hTrace ((succ_le_lt A C _ _).mp hPaid) hf ht hTable.2.2.2.2
   (fun j _=>twoHeadMove3539 A P H0 _ _ _ _ 1 0 j hm0 hm3)
 rw [scEq3005 A P] at hf'
 exact hf'

#print axioms reverseActualStep3547
#print axioms actualReverseAll3547
#print axioms actualReverseExit3547
end ATG.PAResearch.Z3547
namespace ATG.PAResearch.Z3547
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def fullCopyTime3547(start L:A.α):A.α:=A.succ (A.add (A.succ (A.succ (A.add start (A.succ L)))) L)
include P in
theorem fullCopyTimeExact3547(start L:A.α):
 fullCopyTime3547 A start L=A.add start (A.add (A.add L L) (num M 4)):=by
 unfold fullCopyTime3547
 rw [numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0]
 simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0,succ_add A C,add_assoc A C]

include P in
theorem exitLeft3547(H0:A.α→A.α)(V:A.α→A.α→A.α)(L:A.α)
 (h:V (num M 3) A.zero=num M 2):
 exitV3547 A P H0 V L (num M 3) A.zero=num M 2:=by
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have hp:A.zero≠A.succ L:=fun he=>(C).noZero L he.symm
 have hc:¬Copied3547 A P (num M 3) A.zero L:=fun he=>lt_irrefl A C _ he.2.1
 simpa [exitV3547,copyV3539,twoHeads3539,hn,hp,revV3547,hc] using h

include P in
theorem exitRight3547(H0:A.α→A.α)(V:A.α→A.α→A.α)(L:A.α):
 exitV3547 A P H0 V L (num M 3) (A.succ L)=num M 2:=by
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 simp [exitV3547,copyV3539,twoHeads3539,hn]

include P in
theorem exitPayload3547(H0:A.α→A.α)(V:A.α→A.α→A.α)(L p j idx:A.α)
 (hCounter:∀i,leP A i L→V A.zero (A.succ i)=(if (M).bit i p then num M 1 else A.zero))
 (hj:ltP A j L)(hi:A.add j (A.succ idx)=L):
 exitV3547 A P H0 V L (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero):=by
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have hp:A.succ j≠A.succ L:=by intro h;have he: j=L:=(C).inj _ _ h;rw [he] at hj;exact lt_irrefl A C _ hj
 have hc:Copied3547 A P (num M 3) (A.succ j) L:=⟨rfl,succ_pos A C _,(succ_le_lt A C _ _).mpr hj⟩
 have hidx:leP A idx L:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C idx)) (by rw [←hi];exact add_ge_right A C _ _)
 have hpos:A.add (A.succ j) (A.succ idx)=A.succ L:=by rw [succ_add A C,hi]
 simpa [exitV3547,copyV3539,twoHeads3539,hn,hp,revV3547,hc,revLookupExact3547 A P L (A.succ j) (A.succ idx) hpos] using hCounter idx hidx

-- Complete actual prepared payload copy from eend through actual reverse
-- ecopy exit. Every result concerns same original represented W, inputs
-- unmodified, and a fixed internal p; no fictitious next history.
include P in
theorem actualFullCopy3547(raw:List Bool)(n T start W F L p:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hPaid:leP A (fullCopyTime3547 A start L) T)
 (h0:H0 A.zero=A.succ A.zero)(h3:H0 (num M 3)=A.zero)
 (hCounter:∀idx,leP A idx L→V A.zero (A.succ idx)=(if (M).bit idx p then num M 1 else A.zero))
 (hMarked:(M).bit L p)(hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hLeft:V A.zero A.zero=num M 2)(hCodeLeft:V (num M 3) A.zero=num M 2)(hTable:OCopyRows3539 raw):
 let Hbase:=twoHeads3539 A P H0 L (A.succ A.zero)
 let Vf:=exitV3547 A P Hbase V L
 Frame3370 A P (num M 2202) (num M 12) n T (fullCopyTime3547 A start L) (num M copyExit3539) W
    (twoHeads3539 A P Hbase A.zero L) Vf∧
 Vf (num M 3) A.zero=num M 2∧Vf (num M 3) (A.succ L)=num M 2∧
 ∀j idx,ltP A j L→A.add j (A.succ idx)=L→
    Vf (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero):=by
 let S:=A.succ (A.succ (A.add start (A.succ L)))
 let Hbase:=twoHeads3539 A P H0 L (A.succ A.zero)
 have hS:leP A S T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ((succ_le_lt A C _ _).mp hPaid))
 have hBase:=actualEendMarker3539 A P raw n T start W F L p H0 V hTrace hInit hS h0 h3 hCounter hMarked hRight hTable
 have hHead0:Hbase A.zero=L:=by simp [Hbase,twoHeads3539]
 have hn:num M 3≠A.zero:=by intro h;have hz:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have hHead3:Hbase (num M 3)=A.succ A.zero:=by simp [Hbase,twoHeads3539,hn]
 have hRead:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧V A.zero h=num M tr:=by
   intro h hh hL
   have hne:h≠A.zero:=fun he=>lt_not_le A C _ _ hh (by rw [he];exact le_refl A C _)
   obtain ⟨idx,he⟩:=(zero_or_succ A C h).resolve_left hne
   subst h
   have hi:leP A idx L:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hL
   rw [hCounter idx hi]
   by_cases h:(M).bit idx p
   · exact ⟨1,by decide,by simp [h]⟩
   · exact ⟨0,by decide,by simp [h,show num M 0=A.zero from rfl]⟩
 exact ⟨actualReverseExit3547 A P raw n T S W F L Hbase V hTrace hBase hHead0 hHead3 hPaid hRead hLeft hTable,
   exitLeft3547 A P Hbase V L hCodeLeft,exitRight3547 A P Hbase V L,
   fun j idx hj he=>exitPayload3547 A P Hbase V L p j idx hCounter hj he⟩
#print axioms fullCopyTimeExact3547
#print axioms exitLeft3547
#print axioms exitRight3547
#print axioms exitPayload3547
#print axioms actualFullCopy3547
end ATG.PAResearch.Z3547
