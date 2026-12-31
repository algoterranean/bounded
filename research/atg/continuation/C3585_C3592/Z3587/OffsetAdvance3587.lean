import ExpandedRead3587
import SkipRow3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 6000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem physicalRowLength3587(q z:A.α):
 rowLen3523 A P q z=A.add (A.add (unaryDest3531 A q z) (unaryDest3531 A q z)) (num M 16):=by
 rw [rowLenUnary3531 A P]
 have ht:num M 2=twoA A:=by
   change A.add (A.add A.zero (oneA A)) (oneA A)=twoA A
   rw [zero_add A C,add_one A C];rfl
 rw [ht,two_mul A C,add_comm A C (num M 16)]
-- Actual skipped-row endpoint equals exact next represented source
-- row physical address.  The initial physical code sentinel is offset0;
-- each row starts at succ(beta offset).
include P in
theorem physicalOffsetAdvance3587(q da dc oa oc count r:A.α)
 (ho:Offsets3523 A P da dc q count oa oc)(hr:ltP A r count):
 skipEnd3587 A P (A.succ (beta E oa oc r)) (unaryDest3531 A q (beta E da dc r))=
   A.succ (beta E oa oc (A.succ r)):=by
 rw [skipEndExact3587 A P,←physicalRowLength3587 A P,ho.2 r hr,succ_add A C]
#print axioms physicalRowLength3587
#print axioms physicalOffsetAdvance3587
end ATG.PAResearch.Z3587
