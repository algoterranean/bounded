import OwnerApps3109
import ClausePartition3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem clauseCloseUnique3109(Q:A.α→A.α→Prop)(L j:A.α)
    (hc:ClauseGrammarI M L Q)(ho:Q j (oneA A)):A.succ j=L:=by
  obtain ⟨ep,hep,hopen,hclose,hcov⟩:=hc.2
  have hu:=hc.1.2.2
  rcases hcov j (oneA A) ho with hh|hh|⟨i,a,p,hlit,_,hlo,hhi,_⟩
  · exact False.elim ((C).noZero _ hh.2)
  · rw [hh.1,←scEq3005 A P];exact hep
  · have hhi':leP A j (literalEnd3093 A i a):=by
      change leP A j (A.add i (A.add a (nv M 2))) at hhi
      have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
        rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
      rw [htwo] at hhi
      exact hhi
    rcases literalOccupied3093 A P Q i a p j hlit hlo hhi' with h|h|h|h
    · have he:=hu _ _ _ ho h
      rw [←show num M 1=oneA A from zero_add A C _,numNV3085 A P] at he
      have :1=2:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      rw [←show num M 1=oneA A from zero_add A C _,numNV3085 A P] at he
      have :1=3:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      rw [←show num M 1=oneA A from zero_add A C _,numNV3085 A P] at he
      have :1=4:=numInj2981 A P he
      omega
    · have he:=hu _ _ _ ho h
      rw [←show num M 1=oneA A from zero_add A C _,numNV3085 A P] at he
      have :1=5:=numInj2981 A P he
      omega

include P in
theorem clauseLengthUnique3109(R:A.α→A.α→Prop)(t L L':A.α)
    (hc:ClauseGrammarI M L (RawWindowCode M R t L))
    (hc':ClauseGrammarI M L' (RawWindowCode M R t L')):L=L':=by
  have oneSide(l l':A.α)(h:ClauseGrammarI M l (RawWindowCode M R t l))
      (h':ClauseGrammarI M l' (RawWindowCode M R t l'))(hle:leP A l l'):l=l':=by
    obtain ⟨ep,hep,_,hclose,_⟩:=h.2
    have hep':A.succ ep=l:=by rw [←scEq3005 A P];exact hep
    have hl:ltP A ep l:=hep' ▸ lt_self_succ A C _
    have hl':ltP A ep l':=lt_le_trans A C _ _ _ hl hle
    have hclose':RawWindowCode M R t l' ep (oneA A):=⟨(strictPA3085 A P _ _).mpr hl',hclose.2⟩
    exact hep'.symm.trans (clauseCloseUnique3109 A P _ _ _ h' hclose')
  rcases trichotomy A C L L' with h|h|h
  · exact oneSide L L' hc hc' (lt_le A _ _ h)
  · exact h
  · exact (oneSide L' L hc' hc (lt_le A _ _ h)).symm

#print axioms clauseCloseUnique3109
#print axioms clauseLengthUnique3109
end ATG.PAResearch.L2781
