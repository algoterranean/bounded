import RawPartition3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- No other opening delimiter may occur inside an actual raw clause.
-- This follows from its original BlockOK and raw literal partition.
include P in
theorem clauseOpenUnique3093(Q:A.α→A.α→Prop)(L j:A.α)
    (hc:ClauseGrammarI M L Q)(ho:Q j A.zero):j=A.zero:=by
  obtain ⟨ep,_,hopen,hclose,hcov⟩:=hc.2
  have hu:=hc.1.2.2
  rcases hcov j A.zero ho with hh|hh|⟨i,a,p,hlit,_,hlo,hhi,_⟩
  · exact hh.1
  · have he:=hh.2
    change num M 0=oneA A at he
    rw [←show num M 1=oneA A from zero_add A C _] at he
    have :0=1:=numInj2981 A P he
    omega
  · have hhi':leP A j (literalEnd3093 A i a):=by
      change leP A j (A.add i (A.add a (nv M 2))) at hhi
      have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
        rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
      rw [htwo] at hhi
      exact hhi
    rcases literalOccupied3093 A P Q i a p j hlit hlo hhi' with h|h|h|h
    · have he:=hu _ _ _ ho h
      change num M 0=nv M 2 at he
      rw [numNV3085 A P] at he
      have :0=2:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      change num M 0=nv M 3 at he
      rw [numNV3085 A P] at he
      have :0=3:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      change num M 0=nv M 4 at he
      rw [numNV3085 A P] at he
      have :0=4:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      change num M 0=nv M 5 at he
      rw [numNV3085 A P] at he
      have :0=5:=numInj2981 A P he
      omega

-- Distinct raw clause windows are nonoverlapping inside the global
-- original token stream; no external list of windows is required.
include P in
theorem clauseDisjoint3093(R:A.α→A.α→Prop)(t L j L':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M R t L))
    (hc':ClauseGrammarI M L' (RawWindowCode M R j L'))(hij:ltP A t j):
    leP A (A.add t L) j:=by
  by_cases ht:ltP A j (A.add t L)
  · obtain ⟨d,hd⟩:=hij
    have hd':ltP A (A.succ d) L:=add_lt_cancel_left A C _ _ t (hd.symm ▸ ht)
    obtain ⟨ep,_,ho,_,_⟩:=hc'.2
    have hR:R j A.zero:=by
      have hR':R (A.add j A.zero) A.zero:=ho.2
      rw [(C).add0] at hR'
      exact hR'
    have hwindow:RawWindowCode M R t L (A.succ d) A.zero:=
      ⟨(strictPA3085 A P _ _).mpr hd',by change R (A.add t (A.succ d)) A.zero;rw [hd];exact hR⟩
    exact False.elim ((C).noZero _ (clauseOpenUnique3093 A P _ _ _ hc hwindow))
  · exact not_lt_le A C _ _ ht

#print axioms clauseOpenUnique3093
#print axioms clauseDisjoint3093
end ATG.PAResearch.L2781
