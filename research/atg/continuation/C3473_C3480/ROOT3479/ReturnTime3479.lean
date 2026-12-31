import ReturnBound3479
import PositiveReturn3475
import FlipSweep3473
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3459
open ATG.PAResearch.Z3475 ATG.PAResearch.A3473
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem positiveTimeExact3479(start K:A.α):
 positiveReturnTime3475 A P start K=A.add start (A.add K (num M 7)):=by
 unfold positiveReturnTime3475
 rw [numSucc2973 A P 6,numSucc2973 A P 5]
 simp only [succ_add A C,(C).addS,add_assoc A C]
include P in
theorem sweepTimeExact3479(start K a:A.α):
 flipSweepTime3473 A start K a=A.add start (A.add K (A.succ (A.succ (A.succ a)))):=by
 unfold flipSweepTime3473
 simp only [(C).addS]
#print axioms positiveTimeExact3479
#print axioms sweepTimeExact3479
end ATG.PAResearch.ROOT3479
