import ActionCells3627
import SourceSelect3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3555 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Actual source frame is recovered at the very same next-row address.
-- Physical work tape values are the literal six command patch, not
-- arbitrary new functions with a claimed next-row identity.
include P in
theorem sourceNextFrame3627(q b n U i st ip st' ip' J base S N d new0 new1 newO:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)(val:Nat→Nat)
 (hBase:SFrame A P q b n U i st ip J H V)
 (hSt:(M).bit (sStateAt M q b n U (sc M i) st') J)
 (hIp:(M).bit (sInputAt M q b n U (sc M i) ip') J)
 (h0:leP A new0 U)(hB0:(M).bit (sHeadAt M q b n U (sc M i) (num M 0) new0) J)
 (h1:leP A new1 U)(hB1:(M).bit (sHeadAt M q b n U (sc M i) (num M 1) new1) J)
 (hu0:sWorkUpdate M q b n U i (num M 0) (H (num M 0)) (num M (val 0)) J)
 (hu1:sWorkUpdate M q b n U i (num M 1) (H (num M 1)) (num M (val 1)) J):
 let HH:=actHeads3627 A P H base S new0 new1 newO
 let VV:=actVAt3595 A P HH (selectedPrepV3603 A P V S N d) val 6
 SFrame A P q b n U (sc M i) st' ip' J (HH 6) VV:=by
 dsimp only
 refine ⟨hSt,hIp,?_⟩
 intro j hj
 obtain ⟨k,hk,hj'⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
 have hlt:k<2:=by
   by_contra h
   have he:k=2:=by omega
   subst k;rw [hj'] at hj;exact lt_irrefl A C _ hj
 subst j
 have h0':actHeads3627 A P H base S new0 new1 newO 6 (num M 0)=new0:=by simp [actHeads3627,numEq3370 A P]
 have h1':actHeads3627 A P H base S new0 new1 newO 6 (num M 1)=new1:=by simp [actHeads3627,numEq3370 A P]
 have he:k=0∨k=1:=by omega
 rcases he with rfl|rfl
 · rw [h0'];refine ⟨h0,hB0,?_⟩
   intro p hp
   rw [finalActWork3627 A P H (selectedPrepV3603 A P V S N d) val base S new0 new1 newO p 0 (by decide),selectedPrepWork3627 A P V S N d p 0 (by decide)]
   by_cases hz:p=H (num M 0)
   · rw [if_pos hz];exact (hu0 p hp).1 hz
   · rw [if_neg hz]
     have hc:pairAtI M J (sCellAt M q b n U i (num M 0) p) (V (num M 0) p):=(hBase.2.2 _ hj).2.2 p hp
     exact (pairTransport3245 A P J J _ _ _ ((hu0 p hp).2 hz).1 ((hu0 p hp).2 hz).2).mp hc
 · rw [h1'];refine ⟨h1,hB1,?_⟩
   intro p hp
   rw [finalActWork3627 A P H (selectedPrepV3603 A P V S N d) val base S new0 new1 newO p 1 (by decide),selectedPrepWork3627 A P V S N d p 1 (by decide)]
   by_cases hz:p=H (num M 1)
   · rw [if_pos hz];exact (hu1 p hp).1 hz
   · rw [if_neg hz]
     have hc:pairAtI M J (sCellAt M q b n U i (num M 1) p) (V (num M 1) p):=(hBase.2.2 _ hj).2.2 p hp
     exact (pairTransport3245 A P J J _ _ _ ((hu1 p hp).2 hz).1 ((hu1 p hp).2 hz).2).mp hc
#print axioms sourceNextFrame3627
end ATG.PAResearch.Z3627
