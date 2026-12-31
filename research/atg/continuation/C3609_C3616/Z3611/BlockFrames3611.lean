import BlockSyntax3611
import ExpandedSkip3603
namespace ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
noncomputable def blockHeads3611(H:A.α→A.α)(S k c:A.α):A.α→A.α:=
 atHead3555 A P (atHead3555 A P H 3 (A.succ c)) 4 (A.succ (A.add S k))
include P in
theorem blockReify3611(N q b n T start W ip oa oc S k c:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start (num M 229) ip W H V)(hShape:shapeI2997 M q b n T start W)
 (hp:BlockPacket3611 A P q b n T start W ip oa oc S k c):
 Frame3378 A P q b n T (blockNow3611 A start k c) (num M 229) ip W (blockHeads3611 A P H S k c) V:=by
 obtain ⟨_,hst,hin,h3,h3b,h4,h4b,hother,hcells⟩:=hp
 refine ⟨hst,hin,?_⟩
 intro j hj
 have hHead:leP A (blockHeads3611 A P H S k c j) T∧
   (M).bit (headAtI M q b n T (blockNow3611 A start k c) j (blockHeads3611 A P H S k c j)) W:=by
   by_cases h4j:j=num M 4
   · subst j;simpa [blockHeads3611,atHead3555] using And.intro h4 h4b
   · by_cases h3j:j=num M 3
     · subst j;simpa [blockHeads3611,atHead3555,h4j] using And.intro h3 h3b
     · obtain ⟨u,hu,hob,hnb⟩:=hother j hj h3j h4j
       obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
       obtain ⟨_,_,_,hU⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
       have he:u=H j:=((hU u hu).mp hob).trans ((hU (H j) h0).mp h0b).symm
       subst u;simpa [blockHeads3611,atHead3555,h3j,h4j] using And.intro hu hnb
 refine ⟨hHead.1,hHead.2,?_⟩
 intro p hpt
 obtain ⟨hh,hl⟩:=hcells j p hj hpt
 exact (pairTransport3245 A P W W _ _ _ hh hl).mp ((hBase.2.2 j hj).2.2 p hpt)
include P in
theorem blockRepack3611(q b n T start W ip oa oc S k c:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hc:c=beta E oa oc (A.mul k (num M 36)))
 (hBase:Frame3378 A P q b n T start (num M 229) ip W H V)
 (hf:Frame3378 A P q b n T (blockNow3611 A start k c) (num M 229) ip W (blockHeads3611 A P H S k c) V):
 BlockPacket3611 A P q b n T start W ip oa oc S k c:=by
 have h3:=hf.2.2 (num M 3) (tapeLt3370 A P 3 (by decide))
 have h4:=hf.2.2 (num M 4) (tapeLt3370 A P 4 (by decide))
 have hne:num M 3≠num M 4:=by intro he;have ht:=numInj2981 A P he;omega
 have h3':leP A (A.succ c) T∧(M).bit (headAtI M q b n T (blockNow3611 A start k c) (num M 3) (A.succ c)) W:=by
   simpa [blockHeads3611,atHead3555,hne] using And.intro h3.1 h3.2.1
 have h4':leP A (A.succ (A.add S k)) T∧(M).bit (headAtI M q b n T (blockNow3611 A start k c) (num M 4) (A.succ (A.add S k))) W:=by
   simpa [blockHeads3611,atHead3555] using And.intro h4.1 h4.2.1
 refine ⟨hc,hf.1,hf.2.1,h3'.1,h3'.2,h4'.1,h4'.2,?_,?_⟩
 · intro j hj h3j h4j
   have ho:=hBase.2.2 j hj
   refine ⟨H j,ho.1,ho.2.1,?_⟩
   simpa [blockHeads3611,atHead3555,h3j,h4j] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   exact pairBits3269 A P W W _ _ _ ((hBase.2.2 j hj).2.2 p hp) ((hf.2.2 j hj).2.2 p hp)

include P in
theorem blockChainShift3611(x y:A.α)(ds:Nat→A.α)(j:Nat):
 skipChainPos3587 A P (A.add x y) ds j=A.add x (skipChainPos3587 A P y ds j):=by
 induction j with
 |zero=>rfl
 |succ j ih=>simp only [skipChainPos3587,skipEndExact3587 A P,ih,add_assoc A C]
#print axioms blockReify3611
#print axioms blockRepack3611
#print axioms blockChainShift3611
end ATG.PAResearch.Z3611
