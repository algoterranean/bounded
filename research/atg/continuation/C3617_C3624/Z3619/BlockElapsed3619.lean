import BlockFrames3611
import StateCheck3579
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta feval push)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- The actual block duration is exactly one selector step plus
-- the difference of the physical offsets, without subtracting in PA.
include P in
theorem blockElapsed3619(q da dc oa oc count r start k:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)
 (hRange:∀j,j<36→ltP A (sourceAt3603 A P r j) count):
 skipChainPos3587 A P (A.succ (blockNow3611 A start k (beta E oa oc r))) (sourceDs3603 A P q da dc r) 36=
 blockNow3611 A start (A.succ k) (beta E oa oc (sourceAt3603 A P r 36)):=by
 have hh:=skipChainOffset3603 A P q da dc oa oc count r 36 ho hRange 36 (by decide)
 have he:A.succ (blockNow3611 A start k (beta E oa oc r))=A.add (A.add start k) (A.succ (beta E oa oc r)):=by rw [blockNow3611,(C).addS]
 rw [he,blockChainShift3611 A P,hh]
 simp [blockNow3611,(C).addS,succ_add A C]

#print axioms blockElapsed3619
end ATG.PAResearch.Z3619
