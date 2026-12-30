import StepAgreement3149
import Initial3029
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
theorem initialAgree3165(n T U V F:A.α)(h:RowAgree3149 A P n T A.zero U V):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW U F) (dynInitial .decision 0)↔
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M codeW V F) (dynInitial .decision 0):=by
  change Eval M (stepEnvI M q b n T (M).zero (M).zero) (stringsI M codeW U F) (dynInitial .decision 0)↔
      Eval M (stepEnvI M q b n T (M).zero (M).zero) (stringsI M codeW V F) (dynInitial .decision 0)
  rw [initialExact3029,initialExact3029]
  unfold initialI3029
  apply and_congr (stateAgree3149 A P n T A.zero U V A.zero h (zero_le A C _))
  apply and_congr (inputAgree3149 A P n T A.zero U V A.zero h (zero_le A C _))
  apply forall_congr';intro j
  apply imp_congr Iff.rfl
  constructor <;> intro hj hjlt
  · obtain ⟨hh,hp⟩:=hj hjlt
    have hl:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hjlt
    exact ⟨(headAgree3149 A P n T A.zero U V j A.zero h hl (zero_le A C _)).mp hh,
      fun p hle=>(cellPairAgree3149 A P n T A.zero U V j p A.zero h hl hle).mp (hp p hle)⟩
  · obtain ⟨hh,hp⟩:=hj hjlt
    have hl:ltP A j (num M 5):=(strictPA3085 A P _ _).mp hjlt
    exact ⟨(headAgree3149 A P n T A.zero U V j A.zero h hl (zero_le A C _)).mpr hh,
      fun p hle=>(cellPairAgree3149 A P n T A.zero U V j p A.zero h hl hle).mpr (hp p hle)⟩
#print axioms initialAgree3165
end ATG.PAResearch.L2781
