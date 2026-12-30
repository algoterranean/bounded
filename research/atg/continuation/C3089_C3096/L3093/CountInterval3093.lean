import StrokeCount3093
import IntervalCore3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval beta push)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "I" => expanded_induction A C

include P in
theorem allStrokeInterval3093(F N u v t d:A.α)(h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hend:leP A (A.add t d) N)(hall:∀k,ltP A k d→isStroke3093 A P F (A.add t k)):
    beta E u v (A.add t d)=A.add (beta E u v t) d:=by
  classical
  have he:=countAffineInterval3093 A P u v d t (oneA A) (by
    intro k hk
    have hi:ltP A (A.add t k) N:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ t hk) hend
    rw [strokePrefixStep3093 A P F N u v _ h hi,if_pos (hall k hk),add_one A C])
  rw [mul_comm A C,show oneA A=A.succ A.zero from rfl,mul_one A C] at he
  exact he

#print axioms allStrokeInterval3093
end ATG.PAResearch.L2781
