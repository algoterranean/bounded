import StrokeCount3093
import IntervalBound3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "three" => num M 3

include P in
theorem strokeIntervalBound3093(F N u v t d:A.α)
    (h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)(hend:leP A (A.add t d) N):
    leP A (beta E u v t) (beta E u v (A.add t d))∧
      leP A (beta E u v (A.add t d)) (A.add (beta E u v t) d):=by
  classical
  apply countIntervalBound3093 A P
  intro k hk
  have hi:ltP A (A.add t k) N:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ t hk) hend
  rw [strokePrefixStep3093 A P F N u v _ h hi]
  split <;> simp

include P in
theorem strokeCountBound3093(F N u v t:A.α)
    (h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)(ht:leP A t N):
    leP A (beta E u v t) t:=by
  have hend:leP A (A.add A.zero t) N:=by rw [zero_add A C];exact ht
  have hu:=(strokeIntervalBound3093 A P F N u v A.zero t h hend).2
  rw [h.1,zero_add A C] at hu
  exact hu

include P in
theorem parserTimesOrdered3093(F N u v i j:A.α)
    (h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hij:ltP A i j)(hj:leP A j N):
    ltP A (A.add (A.mul three i) (beta E u v i)) (A.add (A.mul three j) (beta E u v j)):=by
  obtain ⟨d,hd⟩:=hij
  have hcnt:leP A (beta E u v i) (beta E u v j):=hd ▸ (strokeIntervalBound3093 A P F N u v i (A.succ d) h (hd.symm ▸ hj)).1
  have h3:ltP A A.zero three:=by rw [numSucc2973 A P 2];exact succ_pos A C _
  have hm:=mul_lt_mono_left A C i j three h3 ⟨d,hd⟩
  have hh:=add_lt_mono_left A C _ _ (beta E u v i) hm
  rw [add_comm A C (beta E u v i),add_comm A C (beta E u v i)] at hh
  exact lt_le_trans A C _ _ _ hh (add_mono_left A C _ _ (A.mul three j) hcnt)

include P in
theorem parserTimeFourBound3093(F N u v t:A.α)
    (h:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)(ht:leP A t N):
    leP A (A.add (A.mul three t) (beta E u v t)) (A.mul (num M 4) t):=by
  have hh:=add_mono_left A C _ _ (A.mul three t) (strokeCountBound3093 A P F N u v t h ht)
  have he:A.mul (num M 4) t=A.add (A.mul three t) t:=by
    rw [numSucc2973 A P 3,mul_comm A C,(C).mulS,mul_comm A C t three]
  exact he.symm ▸ hh

#print axioms strokeIntervalBound3093
#print axioms strokeCountBound3093
#print axioms parserTimesOrdered3093
#print axioms parserTimeFourBound3093
end ATG.PAResearch.L2781
