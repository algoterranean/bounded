import FirstFailure3125
import FailedCarry3133
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "τ" => parserTime3093 A P

-- First represented failing clause determines the unique active prefix.
-- Every earlier clause is actually satisfied, and its closing row is
-- strictly before the first failure's final boundary.
include P in
theorem firstFailurePrefix3133(F N x u v start L ep start' L':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hep:A.succ ep=L)
    (hclose:RawWindowCode M (GlobalRawCode M F N) start L ep (oneA A))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hno:∀j,ltP A j start→¬failedClauseRel3125 A P j F N x)
    (hc':ClauseGrammarI M L' (RawWindowCode M (GlobalRawCode M F N) start' L'))
    (hlt:ltP A start' start):
    RawHitI M (RawWindowCode M (GlobalRawCode M F N) start' L') (fun i=>(M).bit i x)∧
    ltP A (τ u v (A.add start' L')) (τ u v (A.add start L)):=by
  have hhit:RawHitI M (RawWindowCode M (GlobalRawCode M F N) start' L') (fun i=>(M).bit i x):=by
    by_contra hn
    obtain ⟨ep',he',_,hcl',_⟩:=hc'.2
    have hep':A.succ ep'=L':=by rw [←scEq3005 A P];exact he'
    exact hno start' hlt ⟨L',ep',hc',hep',hcl',hn⟩
  have hsep:=clauseDisjoint3093 A P _ _ _ _ _ hc' hc hlt
  have hlt':ltP A start (A.add start L):=by
    rw [←hep,(C).addS]
    exact (lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hN:leP A (A.add start L) N:=by
    rw [←hep,(C).addS]
    exact (succ_le_lt A C _ _).mpr ((strictPA3085 A P _ _).mp hclose.2.1)
  exact ⟨hhit,parserTimesOrdered3093 A P F N u v _ _ hcount (le_lt_trans A C _ _ _ hsep hlt') hN⟩

-- Any later raw clause starts at or beyond the first-failure cutoff,
-- so the prior parser word's later candidate owners may be discarded.
include P in
theorem afterFailureStart3133(F N u v start L start' L' ep':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hc':ClauseGrammarI M L' (RawWindowCode M (GlobalRawCode M F N) start' L'))
    (hep':A.succ ep'=L')
    (hclose':RawWindowCode M (GlobalRawCode M F N) start' L' ep' (oneA A))
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hlt:ltP A start start'):
    leP A (τ u v (A.add start L)) (τ u v start'):=by
  have hsep:=clauseDisjoint3093 A P _ _ _ _ _ hc hc' hlt
  have hN:leP A (A.add start' L') N:=by
    rw [←hep',(C).addS]
    exact (succ_le_lt A C _ _).mpr ((strictPA3085 A P _ _).mp hclose'.2.1)
  exact parserTimeMono3109 A P F N u v _ _ hcount hsep (le_trans A C _ _ _ (add_ge_left A _ _) hN)

#print axioms firstFailurePrefix3133
#print axioms afterFailureStart3133
end ATG.PAResearch.L2781
