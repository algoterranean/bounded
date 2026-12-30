import StepAgreement3149
import RowAgreement3149
import FrameShape3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

include P in
theorem shapeAgree3173(n T i U V:A.α)(h:RowAgree3149 A P n T i U V):
    shapeI2997 M q b n T i U↔shapeI2997 M q b n T i V:=by
  unfold shapeI2997
  have st:∀s,(∀j,leP A j (sc M q)→((M).bit (stateAtI M q b n T i j) U↔j=s))↔
      (∀j,leP A j (sc M q)→((M).bit (stateAtI M q b n T i j) V↔j=s)):=by
    intro s
    constructor <;> intro hs j hj
    · exact (stateAgree3149 A P n T i U V j h hj).symm.trans (hs j hj)
    · exact (stateAgree3149 A P n T i U V j h hj).trans (hs j hj)
  have inp:∀p,(∀j,leP A j (sc M n)→((M).bit (inputAtI M q b n T i j) U↔j=p))↔
      (∀j,leP A j (sc M n)→((M).bit (inputAtI M q b n T i j) V↔j=p)):=by
    intro p
    constructor <;> intro hp j hj
    · exact (inputAgree3149 A P n T i U V j h hj).symm.trans (hp j hj)
    · exact (inputAgree3149 A P n T i U V j h hj).trans (hp j hj)
  apply and_congr (exists_congr (fun s=>and_congr Iff.rfl (st s)))
  apply and_congr (exists_congr (fun p=>and_congr Iff.rfl (inp p)))
  apply forall_congr';intro j
  apply imp_congr Iff.rfl
  constructor <;> intro hp hj
  · obtain ⟨⟨a,ha,hat,hhead⟩,hcell⟩:=hp hj
    have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj
    refine ⟨⟨a,ha,hat,?_⟩,?_⟩
    · intro r hr
      exact (headAgree3149 A P n T i U V j r h hj' hr).symm.trans (hhead r hr)
    · intro r hr
      obtain ⟨v,hv,hv'⟩:=hcell r hr
      exact ⟨v,hv,(cellPairAgree3149 A P n T i U V j r v h hj' hr).mp hv'⟩
  · obtain ⟨⟨a,ha,hat,hhead⟩,hcell⟩:=hp hj
    have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hj
    refine ⟨⟨a,ha,hat,?_⟩,?_⟩
    · intro r hr
      exact (headAgree3149 A P n T i U V j r h hj' hr).trans (hhead r hr)
    · intro r hr
      obtain ⟨v,hv,hv'⟩:=hcell r hr
      exact ⟨v,hv,(cellPairAgree3149 A P n T i U V j r v h hj' hr).mpr hv'⟩
#print axioms shapeAgree3173
end ATG.PAResearch.L2781
