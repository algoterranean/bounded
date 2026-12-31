import RawCap3321
import NumericLengthReplay3330
import Unclocked2933
namespace ATG.PAResearch.L3330
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open Arithmetic (feval beta)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C
local notation "M" => actual_PA_words A P
-- A numeric stage admits a marked code by its numerical value, not
-- just bit length; even arbitrary internal codes have paid bitlength.
include P in
theorem markedNumericLength3330(x:A.α)(hx:x≠A.zero):
    leP A ((M).length x) x:=by
  obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L x hx
  have hlen:A.succ i=(M).length x:=(actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
  obtain ⟨p,hp,_⟩:=pow_graph_total_unique A P (twoA A) i
  have hpx:leP A p x:=by
    by_contra hnot
    have hlt:ltP A x p:=by
      apply (strictPA3085 A P _ _).mp
      exact ⟨(le_total A C x p).resolve_right hnot,fun he=>hnot (he ▸ le_refl A C x)⟩
    obtain ⟨r,s,hr,hend'⟩:=(numeric_lt_power_iff A P x i p hp).mp hlt
    obtain ⟨a,c,ha,hend⟩:=hi
    have hsame:=histories_unique E H I i a c r s (fun _ q=>(Q).half q)
      (ha.1.trans hr.1.symm) ha.2 hr.2 i (le_refl A C _)
    have hone:beta E r s i=oneA A:=hsame.symm.trans hend.symm
    have he:(oneA A)=A.zero:=hone.symm.trans hend'.symm
    exact (C).noZero _ he
  rw [←hlen]
  exact le_trans A C _ _ _ (powerGraphLower2933 A P (twoA A) i p (le_refl A C _) hp) hpx
include P in
theorem candidateCodePaid3330(e s:A.α)(he:e≠A.zero)(hs:ltP A e s):
    ltP A ((M).length e) s:=
      le_lt_trans A C _ _ _ (markedNumericLength3330 A P e he) hs
#print axioms markedNumericLength3330
#print axioms candidateCodePaid3330
end ATG.PAResearch.L3330
