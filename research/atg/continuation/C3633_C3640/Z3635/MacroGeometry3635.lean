import ClockBlock3619
import TargetSelect3619
import SelectedFromSource3627
import RewindCode3611
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1200000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def selectTime3635(start consumed N c:A.α):A.α:=
 A.succ (blockNow3611 A (tickTime3579 A start consumed) N c)
noncomputable def targetHeads3635(H:A.α→A.α)(S N c:A.α):A.α→A.α:=
 blockHeads3611 A P H S N c

include P in
theorem targetElapsed3635(q da dc oa oc N start consumed:A.α)(j:Nat)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hN:ltP A N q)(hj:j≤35):
 skipChainPos3587 A P (A.succ (blockNow3611 A (tickTime3579 A start consumed) N (beta E oa oc (A.mul N (num M 36)))))
 (sourceDs3603 A P q da dc (A.mul N (num M 36))) j=
 selectTime3635 A start consumed N (beta E oa oc (sourceAt3603 A P (A.mul N (num M 36)) j)):=by
 have hh:=skipChainOffset3603 A P q da dc oa oc _ (A.mul N (num M 36)) j ho
   (fun i hi=>blockIndexRange3619 A P q N hN i (by omega)) j (by omega)
 rw [blockNow3611,←(C).addS,blockChainShift3611 A P,hh]
 rw [selectTime3635,blockNow3611,(C).addS]

include P in
theorem targetHeadsReplace3635(H:A.α→A.α)(S N c c':A.α):
 atHead3555 A P (blockHeads3611 A P H S N c) 3 (A.succ c')=
 targetHeads3635 A P H S N c':=by
 funext j
 by_cases h3:j=num M 3
 · subst j
   have hn:num M 3≠num M 4:=by intro he;have h:=numInj2981 A P he;omega
   simp [atHead3555,blockHeads3611,targetHeads3635,hn]
 · simp [atHead3555,blockHeads3611,targetHeads3635,h3]

include P in
theorem targetHeadsLow3635(H:A.α→A.α)(S N c:A.α)(j:Nat)(hj:j<3):
 targetHeads3635 A P H S N c (num M j)=H (num M j):=by
 have h3:num M j≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 have h4:num M j≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 simp [targetHeads3635,blockHeads3611,atHead3555,h3,h4]
include P in
theorem targetHeadsCode3635(H:A.α→A.α)(S N c:A.α):
 targetHeads3635 A P H S N c (num M 3)=A.succ c:=by
 simp [targetHeads3635,blockHeads3611,atHead3555,numEq3370 A P]
include P in
theorem targetHeadsState3635(H:A.α→A.α)(S N c:A.α):
 targetHeads3635 A P H S N c (num M 4)=A.succ (A.add S N):=by simp [targetHeads3635,blockHeads3611,atHead3555]

include P in
theorem spentLow3635(V:A.α→A.α→A.α)(x p:A.α)(j:Nat)(hj:j<4):
 spentClockV3579 A P V x (num M j) p=V (num M j) p:=by
 have hn:num M j≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 simp [spentClockV3579,hn]
include P in
theorem spentAbove3635(V:A.α→A.α→A.α)(x p:A.α)(hp:ltP A x p):
 spentClockV3579 A P V x (num M 4) p=V (num M 4) p:=by
 have hn:p≠x:=fun he=>lt_irrefl A C _ (he ▸ hp)
 simp [spentClockV3579,hn]
include P in
theorem expandedSpent3635(V:A.α→A.α→A.α)(x L p:A.α)
 (h:PhysicalExpandedBits3587 A P V L p):
 PhysicalExpandedBits3587 A P (spentClockV3579 A P V x) L p:=by
 intro j idx hj he
 rw [spentLow3635 A P V x _ 3 (by decide)];exact h j idx hj he

#print axioms targetElapsed3635
#print axioms targetHeadsReplace3635
#print axioms targetHeadsLow3635
#print axioms targetHeadsCode3635
#print axioms targetHeadsState3635
#print axioms spentLow3635
#print axioms spentAbove3635
#print axioms expandedSpent3635
end ATG.PAResearch.Z3635
